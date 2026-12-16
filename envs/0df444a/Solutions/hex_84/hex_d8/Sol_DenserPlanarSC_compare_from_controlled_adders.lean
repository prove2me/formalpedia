-- Prove2me | solution 1 for DenserPlanarSC.compare_from_controlled_adders
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:33:27.861586+00:00
-- url     : https://prove2.me/submissions/6e7d0815-d1b6-439f-ac5e-d02a322e3315

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000

private abbrev W (n : ℕ) := Fin n → Bool
variable {w u d a e a' e' : ℕ}

private def reroute (J : Fin w → Fin u) : RGate w → RGate u
  | .not t => .not (J t)
  | .cnot i t => .cnot (J i) (J t)
  | .toffoli i j t => .toffoli (J i) (J j) (J t)
  | .andUncompute i j t => .andUncompute (J i) (J j) (J t)

private lemma countMap (J : Fin w → Fin u) (C : List (RGate w)) :
    toffoliCount (C.map (reroute J)) = toffoliCount C := by
  unfold toffoliCount
  induction C with
  | nil => rfl
  | cons g C ih => cases g <;> simp [reroute,ih]

open Classical in
private def overlay (J : Fin w → Fin u) (s : W u) (x : W w) : W u :=
  fun k => if h : ∃ i, J i = k then x h.choose else s k

private lemma readAt (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (x : W w) (i : Fin w) : overlay J s x (J i) = x i := by
  have h : ∃ j, J j = J i := ⟨i,rfl⟩
  unfold overlay
  rw [dif_pos h,hj h.choose_spec]

private lemma packUpdate (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (x : W w) (i : Fin w) (b : Bool) :
    overlay J s (Function.update x i b) = Function.update (overlay J s x) (J i) b := by
  funext k
  by_cases h : J i = k
  · subst k; simp [readAt J hj]
  rw [Function.update_of_ne (Ne.symm h)]
  unfold overlay
  split
  next hk =>
    exact Function.update_of_ne (show hk.choose ≠ i by
      intro he; exact h (he ▸ hk.choose_spec)) _ _
  · rfl

private lemma routeGate (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (g : RGate w) (x : W w) :
    (reroute J g).apply (overlay J s x) = (g.apply x).map (overlay J s) := by
  cases g <;> simp only [reroute,RGate.apply,xorWire,readAt J hj, ne_eq,hj.eq_iff] <;>
    (try split_ifs) <;> simp [packUpdate J hj]

private lemma routeRun (J : Fin w → Fin u) (hj : Function.Injective J)
    (s : W u) (C : List (RGate w)) (x y : W w) (h : evalCircuit C x = some y) :
    evalCircuit (C.map (reroute J)) (overlay J s x) = some (overlay J s y) := by
  have aux (L : List (RGate w)) (p : Option (W w)) :
      (L.map (reroute J)).foldl (fun r g => r.bind g.apply) (p.map (overlay J s)) =
      (L.foldl (fun r g => r.bind g.apply) p).map (overlay J s) := by
    induction L generalizing p with
    | nil => rfl
    | cons g L ih =>
      simp only [List.map_cons,List.foldl_cons]
      cases p with
      | none => exact ih none
      | some z =>
        simp only [Option.map_some,Option.bind_some,routeGate J hj]
        exact ih _
  exact (aux C (some x)).trans (congrArg (Option.map (overlay J s)) h)

private lemma overlayEq (J : Fin w → Fin u) (s t : W u) (x : W w)
    (h : ∀ i, t (J i) = x i) (ho : ∀ k, (¬∃ i, J i = k) → s k = t k) :
    overlay J s x = t := by
  funext k
  unfold overlay
  split
  next hi => rw [← h,hi.choose_spec]
  next hi => exact ho k hi
variable {n : ℕ}

private abbrev Mode (w : ℕ) := Option (Fin w)
private abbrev Circ (w : ℕ) := List (RGate w)
private def ena (m : Mode w) (s : W w) : Bool :=
  match m with
  | none => true
  | some c => s c
private def free (m : Mode w) (i : Fin w) := m ≠ some i
private def pulse (m : Mode w) (k : Bool) (x : Fin w) : Circ w :=
  if k then match m with
  | none => [.not x]
  | some c => [.cnot c x]
  else []

@[simp] private lemma countApp (C D : Circ w) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  simp [toffoliCount]
@[simp] private lemma pulseCost (m : Mode w) (k : Bool) (x : Fin w) :
    toffoliCount (pulse m k x) = 0 := by cases k <;> cases m <;> rfl

private lemma chain {C D : Circ w} {s t u : W w} (h : evalCircuit C s = some t)
    (g : evalCircuit D t = some u) : evalCircuit (C ++ D) s = some u := by
  unfold evalCircuit at *
  rw [List.foldl_append,h,g]

@[simp] private lemma xorAt (s : W w) (i : Fin w) (b : Bool) :
    xorWire s i b i = (s i ^^ b) := by simp [xorWire]
private lemma xorAway (s : W w) {i j : Fin w} (b : Bool) (h : j ≠ i) :
    xorWire s i b j = s j := Function.update_of_ne h _ _
private lemma enaXor {m : Mode w} {i : Fin w} (h : free m i) (s : W w) (b : Bool) :
    ena m (xorWire s i b) = ena m s := by
  cases m with
  | none => rfl
  | some c =>
    exact xorAway s b (show c ≠ i by simpa [free] using h)

private lemma pulseRun (m : Mode w) (k : Bool) (x : Fin w)
    (h : k = true → free m x) (s : W w) :
    evalCircuit (pulse m k x) s = some (xorWire s x (k && ena m s)) := by
  cases k with
  | false => simp [pulse,evalCircuit,xorWire]
  | true =>
    cases m with
    | none => rfl
    | some c =>
      have hn : c ≠ x := by simpa [free] using h
      simp [pulse,evalCircuit,RGate.apply,ena,hn]

private lemma splitNat (y : ℕ) : ∃ k z, y = Nat.bit k z := by
  rcases Nat.even_or_odd y with ⟨z,h⟩|⟨z,h⟩
  · exact ⟨false,z,by simp; omega⟩
  · exact ⟨true,z,by simp; omega⟩
private lemma valStep (v : W (n+1)) :
    bitsToNat v = Nat.bit (v 0) (bitsToNat (fun i : Fin n => v i.succ)) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_succ,pow_succ,Fin.val_zero,pow_zero]
  have aux (i : Fin n) : (if v i.succ then 2^i.val * 2 else 0) =
      (if v i.succ then 2^i.val else 0) * 2 := by split <;> simp
  simp_rw [aux,← Finset.sum_mul]
  cases v 0 <;> simp <;> ring

private def sn (x : W n) (b : Bool) : W (n+1) := Fin.snoc (α := fun _ => Bool) x b
private lemma valSn (x : W n) (b : Bool) :
    bitsToNat (sn x b) = bitsToNat x + if b then 2^n else 0 := by
  unfold bitsToNat sn
  rw [Fin.sum_univ_castSucc]
  simp
private lemma bound (x : W n) : bitsToNat x < 2^n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [valStep,pow_succ]
    have := ih (fun i => x i.succ)
    cases x 0 <;> simp <;> omega

private lemma inverse (x : W n) : natToBits n (bitsToNat x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [valStep]
    funext i
    cases i using Fin.cases with
    | zero => simp [natToBits]
    | succ j =>
      simpa [natToBits,Nat.testBit_bit_succ] using congrFun (ih (fun i => x i.succ)) j

private lemma representWord (v : ℕ) (hv : v < 2^n) : ∃ x : W n, bitsToNat x = v := by
  induction n generalizing v with
  | zero => exact ⟨fun _ => false,by simp at hv; simp [bitsToNat]; omega⟩
  | succ n ih =>
    obtain ⟨k,z,rfl⟩ := splitNat v
    rw [pow_succ] at hv
    obtain ⟨x,hx⟩ := ih z (by cases k <;> simp at hv <;> omega)
    refine ⟨Fin.cons k x,?_⟩
    rw [valStep,← hx]
    simp
private lemma period (x : W n) : natToBits n (bitsToNat x + 2^n) = x := by
  have modEq (v : ℕ) : natToBits n (v % 2^n) = natToBits n v := by
    funext i
    simp [natToBits,Nat.testBit_mod_two_pow,i.isLt]
  rw [← modEq, Nat.add_mod_right,modEq,inverse]

private lemma encode {v : ℕ} {x : W n}
    (h : v = bitsToNat x ∨ v = bitsToNat x + 2^n) : natToBits n v = x := by
  rcases h with rfl|rfl
  · exact inverse _
  · exact period _

private lemma subtractPair (x : W n) (z d : Bool) (l : ℕ) (hl : l < 2^n) :
    ∃ v : W n,
      ctrlAddConstMap (n+1) (if l = 0 then 0 else 2^(n+1)-l) (sn (sn x z) d) =
        sn (sn v (z ^^ (d && decide (bitsToNat x < l)))) d ∧
      ctrlAddConstMap n l (sn v d) = sn x d := by
  have hx := bound x
  by_cases h : d = false ∨ l = 0
  · refine ⟨x,?_⟩
    rcases h with rfl|rfl <;> simp [sn,ctrlAddConstMap,inverse]
  push Not at h
  obtain ⟨hd,hl0⟩ := h
  have : d = true := by cases d <;> simp_all
  subst d
  let r := if bitsToNat x < l then bitsToNat x + 2^n - l else bitsToNat x - l
  obtain ⟨v,hv⟩ := representWord (n := n) r (by unfold r; split <;> omega)
  refine ⟨v,?_,?_⟩
  · simp only [ctrlAddConstMap,sn,Fin.init_snoc,Fin.snoc_last,if_neg hl0,if_true,Bool.true_and]
    apply congrArg (fun y : W (n+1) => sn y true)
    apply encode
    change bitsToNat (sn x z) + _ = bitsToNat (sn v _) ∨ bitsToNat (sn x z) + _ = bitsToNat (sn v _) + _
    rw [valSn,valSn,pow_succ]
    unfold r at hv
    by_cases ht : bitsToNat x < l <;> cases z <;> simp [ht] at hv ⊢ <;> omega
  · simp only [ctrlAddConstMap,sn,Fin.init_snoc,Fin.snoc_last,if_true]
    apply congrArg (fun y : W n => sn y true)
    apply encode
    unfold r at hv
    split at hv <;> omega

private def shiftWires (d : ℕ) (ha : a ≤ a') (he : e ≤ e') :
    Fin (d+a+e) → Fin (d+1+a'+e') :=
  Fin.append (Fin.append
    (fun i : Fin d => (i.castSucc.castAdd a').castAdd e')
    (fun i : Fin a => (Fin.natAdd (d+1) (i.castLE ha)).castAdd e'))
    (fun i : Fin e => Fin.natAdd (d+1+a') (i.castLE he))

private lemma shiftInj (d : ℕ) (ha : a ≤ a') (he : e ≤ e') :
    Function.Injective (shiftWires d ha he) := by
  unfold shiftWires
  rw [Fin.append_injective_iff,Fin.append_injective_iff]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j h; apply Fin.ext; simpa using congrArg Fin.val h
  · intro i j h; apply Fin.ext; simpa using congrArg Fin.val h
  · intro i j h
    have := congrArg Fin.val h
    simp at this
    omega
  · intro i j h; apply Fin.ext; simpa using congrArg Fin.val h
  · intro i j
    cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;>
      intro h <;> have H := congrArg Fin.val h <;> simp at H <;> omega


private lemma layoutShift (ha : a ≤ a') (he : e ≤ e') (x : W d) (b : Bool) (δ : W e')
    (i : Fin (d+a+e)) :
    layout (sn x b) (fun _ : Fin a' => false) δ (shiftWires d ha he i) =
    layout x (fun _ : Fin a => false) (fun j : Fin e => δ (j.castLE he)) i := by
  unfold layout shiftWires sn
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · cases l using Fin.addCases <;> simp
  · simp

private lemma outside (ha : a ≤ a') (he : e ≤ e') (x y : W d) (b : Bool) (δ : W e')
    (i : Fin (d+1+a'+e')) (hi : ¬∃ j, shiftWires d ha he j = i) :
    layout (sn x b) (fun _ : Fin a' => false) δ i =
    layout (sn y b) (fun _ : Fin a' => false) δ i := by
  unfold layout sn
  cases i using Fin.addCases with
  | right => simp
  | left l =>
    cases l using Fin.addCases with
    | right => simp
    | left k =>
      cases k using Fin.lastCases with
      | last => simp
      | cast j =>
        exact (hi ⟨(j.castAdd a).castAdd e, by simp [shiftWires]⟩).elim

private abbrev Fits (d a e : ℕ) (f : W d → W d) (B : ℝ) :=
  Realizable d a e (fun _ => True) f (fun t => (t:ℝ) ≤ B)

private def state (a : ℕ) (δ : W e) (x : W d) := layout x (fun _ : Fin a => false) δ

private lemma liftRun {C : Circ (d+a+e)} {f : W d → W d}
    (h : Computes C (a := a) (e := e) (fun _ => True) f) (x : W d) (b : Bool) (δ : W e) :
    evalCircuit (C.map (reroute (shiftWires d (le_refl a) (le_refl e))))
      (state a δ (sn x b)) = some (state a δ (sn (f x) b)) := by
  have H := routeRun _ (shiftInj d (le_refl a) (le_refl e)) (state a δ (sn x b))
    C _ _ (h x trivial δ)
  erw [overlayEq _ _ _ _ (layoutShift (le_refl a) (le_refl e) x b δ)
        (outside (le_refl a) (le_refl e) x x b δ),
      overlayEq _ _ _ _ (layoutShift (le_refl a) (le_refl e) (f x) b δ)
        (outside (le_refl a) (le_refl e) x (f x) b δ)] at H
  exact H
private def wire (a e : ℕ) (i : Fin d) := (i.castAdd a).castAdd e
private lemma readWire (a : ℕ) (δ : W e) (x : W d) (i : Fin d) :
    state a δ x (wire a e i) = x i := by simp [wire,state,layout]

private lemma updateData (a : ℕ) (δ : W e) (x : W d) (i : Fin d) (b : Bool) :
    xorWire (state a δ x) (wire a e i) b = state a δ (xorWire x i b) := by
  funext j
  cases j using Fin.addCases with
  | right k =>
    rw [xorAway _ _ (by intro h; have := congrArg Fin.val h; simp [wire] at this; omega)]
    simp [state,layout]
  | left k =>
    cases k using Fin.addCases with
    | right k =>
      rw [xorAway _ _ (by intro h; have := congrArg Fin.val h; simp [wire] at this; omega)]
      simp [state,layout]
    | left k =>
      change xorWire _ _ _ (wire a e k) = state _ _ _ (wire a e k)
      by_cases h : k = i
      · subst k; rw [xorAt,readWire,readWire,xorAt]
      · rw [xorAway _ _ (by intro he; apply h; apply Fin.ext; simpa [wire] using congrArg Fin.val he),
          readWire,readWire,xorAway _ _ h]

private def hi (n : ℕ) := (Fin.last n).castSucc
private def top (n : ℕ) := Fin.last (n+1)
private lemma updHi (x : W n) (b z q : Bool) :
    xorWire (sn (sn x b) z) (hi n) q = sn (sn x (b ^^ q)) z := by
  funext j
  cases j using Fin.lastCases with
  | last => unfold hi; rw [xorAway _ _ (Ne.symm (Fin.castSucc_ne_last _))]; simp [sn]
  | cast i =>
    cases i using Fin.lastCases with
    | last => change xorWire _ (hi n) _ (hi n) = _; rw [xorAt]; simp [hi,sn]
    | cast i =>
      unfold hi
      rw [xorAway _ _ ((Fin.castSucc_injective _).ne (Fin.castSucc_ne_last i))]
      simp [sn]
private lemma updTop (x : W n) (b z q : Bool) :
    xorWire (sn (sn x b) z) (top n) q = sn (sn x b) (z ^^ q) := by
  unfold top
  funext j
  cases j using Fin.lastCases with
  | last => rw [xorAt]; simp [sn]
  | cast i => rw [xorAway _ _ (Fin.castSucc_ne_last i)]; simp [sn]

private def cxHi (n a e : ℕ) (k : Bool) :=
  pulse (some (wire a e (top n))) k (wire a e (hi n))
private def negHi (n a e : ℕ) (k : Bool) :=
  pulse none k (wire a e (hi n))

private lemma cxHiRun (a : ℕ) (δ : W e) (x : W n) (b z k : Bool) :
    evalCircuit (cxHi n a e k) (state a δ (sn (sn x b) z)) =
      some (state a δ (sn (sn x (b ^^ (k && z))) z)) := by
  have ne : wire a e (top n) ≠ wire a e (hi n) := by
    intro he
    have := congrArg Fin.val he
    simp [wire,hi,top] at this
  unfold cxHi
  rw [pulseRun _ _ _ (by simp [free,ne])]
  simp only [ena,readWire,updateData,updHi]
  simp [top,sn]
private lemma negHiRun (a : ℕ) (δ : W e) (x : W n) (b z k : Bool) :
    evalCircuit (negHi n a e k) (state a δ (sn (sn x b) z)) =
      some (state a δ (sn (sn x (b ^^ k)) z)) := by
  unfold negHi
  rw [pulseRun _ _ _ (by simp [free])]
  simp only [ena,Bool.and_true,updateData,updHi]

private def cxTop (n a e : ℕ) (k : Bool) :=
  pulse (some (wire a e (hi n))) k (wire a e (top n))
private def negTop (n a e : ℕ) (k : Bool) :=
  pulse none k (wire a e (top n))

private lemma cxTopRun (a : ℕ) (δ : W e) (x : W n) (b z k : Bool) :
    evalCircuit (cxTop n a e k) (state a δ (sn (sn x b) z)) =
      some (state a δ (sn (sn x b) (z ^^ (k && b)))) := by
  have ne : wire a e (hi n) ≠ wire a e (top n) := by
    intro he
    have := congrArg Fin.val he
    simp [wire,hi,top] at this
  unfold cxTop
  rw [pulseRun _ _ _ (by simp [free,ne])]
  simp only [ena,readWire,updateData,updTop]
  simp [hi,sn]
private lemma negTopRun (a : ℕ) (δ : W e) (x : W n) (b z k : Bool) :
    evalCircuit (negTop n a e k) (state a δ (sn (sn x b) z)) =
      some (state a δ (sn (sn x b) (z ^^ k))) := by
  unfold negTop
  rw [pulseRun _ _ _ (by simp [free])]
  simp only [ena,Bool.and_true,updateData,updTop]

private def exchange (n a e : ℕ) :=
  (cxHi n a e true ++ cxTop n a e true) ++ cxHi n a e true

private lemma swapRun (a : ℕ) (δ : W e) (x : W n) (b z : Bool) :
    evalCircuit (exchange n a e) (state a δ (sn (sn x b) z)) =
      some (state a δ (sn (sn x z) b)) := by
  have H := chain (chain (cxHiRun a δ x b z true) (cxTopRun a δ x _ _ true))
    (cxHiRun a δ x _ _ true)
  cases b <;> cases z <;> exact H

private lemma parts (x : W (n+1)) : ∃ (u : W n) (b : Bool), x = sn u b :=
  ⟨Fin.init x,x (Fin.last n),(Fin.snoc_init_self x).symm⟩

private lemma finish (x : W n) (b z k : Bool) (l : ℕ) (hl : l < 2^n) :
    sn (sn x ((b ^^ (!k)) ^^ (!k)))
      (((z ^^ k) ^^ (k && b)) ^^ ((b ^^ (!k)) && decide (bitsToNat x < l))) =
      compareMap (n+1) (l + if k then 2^n else 0) (sn (sn x b) z) := by
  have hx := bound x
  have hm : compareMap (n+1) (l + if k then 2^n else 0) (sn (sn x b) z) =
      sn (sn x b) (z ^^ decide (bitsToNat (sn x b) < l + if k then 2^n else 0)) := by
    simp [compareMap,sn]; rfl
  rw [hm,valSn]
  cases k <;> cases b <;> by_cases h : bitsToNat x < l <;> simp [h] <;>
    simp [show ¬ bitsToNat x + 2^n < l by omega,show bitsToNat x < l + 2^n by omega]

theorem solution (n a e : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ i y : ℕ, i ≤ n → 1 ≤ y → y < 2 ^ i →
      Realizable (i + 1) a e (fun _ => True) (ctrlAddConstMap i y)
        (fun t => (t : ℝ) ≤ B)) :
    ∀ c : ℕ, 1 ≤ c → c < 2 ^ n →
      Realizable (n + 1) a e (fun _ => True) (compareMap n c)
        (fun t => (t : ℝ) ≤ 2 * B) := by
  have add (i y : ℕ) (hi : i ≤ n) (hy : y < 2^i) :
      Fits (i+1) a e (ctrlAddConstMap i y) B := by
    by_cases hz : y = 0
    · subst y
      refine ⟨[],?_,by simpa [toffoliCount] using hb⟩
      intro v _ δ
      have hv : ctrlAddConstMap i 0 v = v := by
        simp [ctrlAddConstMap,inverse]
      rw [hv]
      rfl
    exact h i y hi (by omega) hy
  intro c hc hn
  cases n with
  | zero => simp at hn; omega
  | succ m =>
    obtain ⟨l,k,hl,rfl⟩ : ∃ (l : ℕ) (k : Bool), l < 2^m ∧ c = l + if k then 2^m else 0 := by
      rw [pow_succ] at hn
      by_cases hlt : c < 2^m
      · exact ⟨c,false,hlt,by simp⟩
      · exact ⟨c-2^m,true,by omega,by simp; omega⟩
    obtain ⟨C,runC,costC⟩ := add (m+1) (if l = 0 then 0 else 2^(m+1)-l) le_rfl
      (by split <;> rw [pow_succ] <;> omega)
    obtain ⟨D,runD,costD⟩ := add m l (Nat.le_succ m) hl
    let D' := D.map (reroute (shiftWires (m+1) (le_refl a) (le_refl e)))
    refine ⟨((((((negTop m a e k ++ cxTop m a e k) ++ negHi m a e (!k)) ++
      exchange m a e) ++ C) ++ exchange m a e) ++ D') ++ negHi m a e (!k),?_,?_⟩
    · intro v _ δ
      obtain ⟨u,z,rfl⟩ := parts v
      obtain ⟨x,b,rfl⟩ := parts u
      let d := b ^^ (!k)
      let t := (z ^^ k) ^^ (k && b)
      have H := chain (chain (chain (negTopRun a δ x b z k) (cxTopRun a δ x _ _ k))
        (negHiRun a δ x _ _ (!k))) (swapRun a δ x _ _)
      obtain ⟨y,hC,hD⟩ := subtractPair x t d l hl
      have RC := runC (sn (sn x t) d) trivial δ
      rw [hC] at RC
      have H' := chain (chain H RC) (swapRun a δ y _ _)
      have RD := liftRun runD (sn y d) (t ^^ (d && decide (bitsToNat x < l))) δ
      rw [hD] at RD
      have R := chain (chain H' RD) (negHiRun a δ x _ _ (!k))
      rw [← finish x b z k l hl]
      exact R
    · simp only [D',countMap,exchange,negTop,cxTop,negHi,cxHi,countApp,pulseCost,
        zero_add,add_zero,Nat.cast_add]
      linarith
