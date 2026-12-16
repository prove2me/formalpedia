-- Prove2me | solution 1 for DenserPlanarSC.segmented_increment
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T06:48:37.397046+00:00
-- url     : https://prove2.me/submissions/1e51ed48-bc7a-4c64-8feb-cc7dc14921b8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs
import Theorems.hex_cd.hex_7f.Thm_DenserPlanarSC_trigger_scan

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
set_option maxHeartbeats 800000
private abbrev W (n : ℕ) := Fin n → Bool
variable {w n : ℕ}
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

private def shiftWires (d : ℕ) (ha : a ≤ a') (he : e ≤ e') :
    Fin (d+a+e) → Fin (d+1+a'+e') :=
  Fin.append (Fin.append
    (fun i : Fin d => (i.succ.castAdd a').castAdd e')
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

private def prepend (b : Bool) (x : W d) : W (d+1) := Fin.cons b x

private lemma layoutShift (ha : a ≤ a') (he : e ≤ e') (x : W d) (b : Bool) (δ : W e')
    (i : Fin (d+a+e)) :
    layout (prepend b x) (fun _ : Fin a' => false) δ (shiftWires d ha he i) =
    layout x (fun _ : Fin a => false) (fun j : Fin e => δ (j.castLE he)) i := by
  unfold layout shiftWires prepend
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · cases l using Fin.addCases <;> simp
  · simp

private lemma outside (ha : a ≤ a') (he : e ≤ e') (x y : W d) (b : Bool) (δ : W e')
    (i : Fin (d+1+a'+e')) (hi : ¬∃ j, shiftWires d ha he j = i) :
    layout (prepend b x) (fun _ : Fin a' => false) δ i =
    layout (prepend b y) (fun _ : Fin a' => false) δ i := by
  unfold layout prepend
  cases i using Fin.addCases with
  | right => simp
  | left l =>
    cases l using Fin.addCases with
    | right => simp
    | left k =>
      cases k using Fin.cases with
      | zero => simp
      | succ j =>
        exact (hi ⟨(j.castAdd a).castAdd e, by simp [shiftWires]⟩).elim

private abbrev Fits (d a e : ℕ) (f : W d → W d) (B : ℝ) :=
  Realizable d a e (fun _ => True) f (fun t => (t:ℝ) ≤ B)

private lemma liftLow (ha : a ≤ a') (he : e ≤ e') {f : W d → W d}
    {g : W (d+1) → W (d+1)} (hg : ∀ b x, g (prepend b x) = prepend b (f x))
    {B B' : ℝ} (hb : B ≤ B') (h : Fits d a e f B) : Fits (d+1) a' e' g B' := by
  obtain ⟨C,hC,ht⟩ := h
  refine ⟨C.map (reroute (shiftWires d ha he)),?_,by rw [countMap]; exact ht.trans hb⟩
  intro x _ δ
  obtain ⟨b,z,rfl⟩ : ∃ b z, x = prepend b z := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
  rw [hg]
  have H := routeRun _ (shiftInj d ha he) (layout (prepend b z) (fun _ : Fin a' => false) δ)
    C _ _ (hC z trivial (fun j => δ (j.castLE he)))
  rw [overlayEq _ _ _ _ (layoutShift ha he z b δ) (outside ha he z z b δ),
      overlayEq _ _ _ _ (layoutShift ha he (f z) b δ) (outside ha he z (f z) b δ)] at H
  exact H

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

private def dest : RGate w → Fin w
  | .not t | .cnot _ t | .toffoli _ _ t | .andUncompute _ _ t => t

@[simp] private lemma zeroSucc (i : Fin w) : (0 : Fin (w+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
private lemma updateP (s : W w) (j : Fin w) (b : Bool) :
    Function.update (prepend true s) j.succ b = prepend true (Function.update s j b) := by
  funext i
  cases i using Fin.cases <;> simp [Function.update_apply,prepend]

private lemma specializeGate (g : RGate (w+1)) (ht : dest g ≠ 0) :
    ∃ f : RGate w, toffoliCount [f] ≤ toffoliCount [g] ∧ ∀ s : W w,
      g.apply (prepend true s) ≠ none →
      g.apply (prepend true s) = (f.apply s).map (prepend true) := by
  have rd (s : W w) (j : Fin w) : prepend true s j.succ = s j := Fin.cons_succ _ _ _
  have rz (s : W w) : prepend true s 0 = true := rfl
  cases g with
  | not t =>
    cases t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t => exact ⟨.not t,le_rfl,fun s _ => by simp [RGate.apply,xorWire,updateP,rd]⟩
  | cnot c t =>
    cases t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t =>
      cases c using Fin.cases with
      | zero => refine ⟨.not t,le_rfl,?_⟩; simp [RGate.apply,xorWire,updateP,rd,rz]
      | succ c =>
        refine ⟨.cnot c t,le_rfl,?_⟩
        intro s; by_cases h : c = t <;> simp [RGate.apply,xorWire,updateP,rd,h]
  | toffoli i j t =>
    cases t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t =>
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact ⟨.not t,Nat.zero_le _,by simp [RGate.apply]⟩
      · rename_i j
        refine ⟨.cnot j t,Nat.zero_le _,?_⟩
        intro s; by_cases h : j = t <;> simp [RGate.apply,xorWire,updateP,rd,rz,h]
      · rename_i i
        refine ⟨.cnot i t,Nat.zero_le _,?_⟩
        intro s; by_cases h : i = t <;> simp [RGate.apply,xorWire,updateP,rd,rz,h]
      · rename_i i j
        refine ⟨.toffoli i j t,le_rfl,?_⟩
        intro s
        simp only [RGate.apply,xorWire,updateP,rd,ne_eq,Fin.succ_inj]
        split <;> simp
  | andUncompute i j t =>
    cases t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t =>
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact ⟨.not t,le_rfl,by simp [RGate.apply]⟩
      · rename_i j
        refine ⟨.cnot j t,le_rfl,?_⟩
        intro s
        simp [RGate.apply,xorWire,updateP,rd,rz]
        intro h he
        simp [h,he]
      · rename_i i
        refine ⟨.cnot i t,le_rfl,?_⟩
        intro s
        simp [RGate.apply,xorWire,updateP,rd,rz]
        intro h he
        simp [h,he]
      · rename_i i j
        refine ⟨.andUncompute i j t,le_rfl,?_⟩
        intro s
        simp only [RGate.apply,updateP,rd,ne_eq,Fin.succ_inj]
        split <;> simp
private lemma specializeList (C : Circ (w+1)) (h : ∀ g ∈ C, dest g ≠ 0) :
    ∃ D : Circ w, toffoliCount D ≤ toffoliCount C ∧ ∀ s t : W w,
      evalCircuit C (prepend true s) = some (prepend true t) → evalCircuit D s = some t := by
  induction C with
  | nil =>
    refine ⟨[],le_rfl,?_⟩
    intro s t H
    have he : prepend true s = prepend true t := Option.some.inj H
    have : s = t := funext fun i => by simpa [prepend] using congrFun he i.succ
    rw [this]; rfl
  | cons g C ih =>
    obtain ⟨f,hf,run⟩ := specializeGate g (h g (by simp))
    obtain ⟨D,hd,go⟩ := ih (fun g hg => h g (by simp [hg]))
    refine ⟨[f] ++ D,?_,?_⟩
    · change _ ≤ toffoliCount ([g] ++ C)
      rw [countApp,countApp]; exact Nat.add_le_add hf hd
    intro s t H
    have fail (L : Circ (w+1)) :
        L.foldl (fun r g => r.bind g.apply) (none : Option (W (w+1))) = none := by
      induction L with
      | nil => rfl
      | cons g L ih => exact ih
    simp only [evalCircuit,List.foldl_cons,Option.bind_some] at H
    have valid : g.apply (prepend true s) ≠ none := by
      intro he; rw [he,fail] at H; contradiction
    rw [run s valid] at H
    cases hu : f.apply s with
    | none => rw [hu,Option.map_none,fail] at H; contradiction
    | some u =>
      rw [hu,Option.map_some] at H
      exact chain (C := [f]) hu (go u t H)
private def front (f : W n → W n) (v : W (n+1)) :=
  prepend (v 0) (if v 0 then f (Fin.tail v) else Fin.tail v)
private def back (f : W n → W n) (v : W (n+1)) :=
  Fin.snoc (α := fun _ => Bool) (if v (Fin.last n) then f (Fin.init v) else Fin.init v) (v (Fin.last n))

private def rot (n : ℕ) : Fin (n+1) → Fin (n+1) := Fin.cons (Fin.last n) Fin.castSucc
private lemma rotInj (n : ℕ) : Function.Injective (rot n) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [rot,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

private def rotW (n : ℕ) : Fin (n+1+3+0) → Fin (n+1+3+0) :=
  Fin.append (Fin.append (fun i => ((rot n i).castAdd 3).castAdd 0)
    (fun i : Fin 3 => (Fin.natAdd (n+1) i).castAdd 0))
    (fun j : Fin 0 => Fin.elim0 j)
private lemma rotWInj (n : ℕ) : Function.Injective (rotW n) := by
  unfold rotW
  rw [Fin.append_injective_iff,Fin.append_injective_iff]
  refine ⟨⟨?_,?_,?_⟩,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  · intro i j he; apply rotInj n; have H := congrArg Fin.val he; exact Fin.ext H
  · intro i j he; apply Fin.ext; simpa using congrArg Fin.val he
  · intro i j he; have H := congrArg Fin.val he; simp at H; omega

private def initW (v : W n) (δ : W 0) := layout v (fun _ : Fin 3 => false) δ
private lemma rotRead (b : Bool) (x : W n) (δ : W 0) (i : Fin (n+1+3+0)) :
    initW (Fin.snoc (α := fun _ => Bool) x b) δ (rotW n i) = initW (prepend b x) δ i := by
  cases i using Fin.addCases with
  | right j => exact Fin.elim0 j
  | left j =>
    cases j using Fin.addCases with
    | right => simp only [initW,layout,rotW,Fin.append_left,Fin.append_right]
    | left k => cases k using Fin.cases <;> simp only [initW,layout,rotW,rot,prepend,Fin.append_left,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc]

private lemma initP (b : Bool) (x : W n) (δ : W 0) :
    initW (prepend b x) δ = prepend b (initW x δ) := by
  funext i
  cases i using Fin.addCases with
  | right j => exact Fin.elim0 j
  | left j =>
    cases j using Fin.addCases with
    | right k =>
      have he : (Fin.natAdd (n+1) k).castAdd 0 = ((Fin.natAdd n k).castAdd 0).succ := by
        apply Fin.ext; simp; omega
      simp only [initW,layout,Fin.append_left,Fin.append_right]
      rw [he]
      simp only [prepend,Fin.cons_succ,Fin.append_left,Fin.append_right]
    | left k =>
      cases k using Fin.cases with
      | zero =>
        simp only [initW,layout,Fin.append_left,prepend,Fin.cons_zero]
        rfl
      | succ i =>
        change _ = prepend b (initW x δ) ((i.castAdd 3).castAdd 0).succ
        simp only [initW,layout,prepend,Fin.cons_succ,Fin.append_left]

private def Both (n : ℕ) (f : W n → W n) (B : ℝ) := Fits n 3 0 f B ∧ Fits (n+1) 3 0 (back f) B
private lemma extractBoth {f : W n → W n} {B : ℝ} (C : Circ (n+1+3+0))
    (ht : ∀ g ∈ C, dest g ≠ 0)
    (hc : Computes (a := 3) (e := 0) C (fun _ => True) (front f))
    (cost : (toffoliCount C : ℝ) ≤ B) : Both n f B := by
  constructor
  · obtain ⟨D,hd,run⟩ := specializeList C ht
    refine ⟨D,?_,(Nat.cast_le.mpr hd).trans cost⟩
    intro x _ δ
    apply run
    erw [← initP,← initP]
    have h : front f (prepend true x) = prepend true (f x) := by simp [front,prepend]
    rw [← h]
    exact hc _ trivial δ
  · refine ⟨C.map (reroute (rotW n)),?_,by rw [countMap]; exact cost⟩
    intro v _ δ
    obtain ⟨x,b,rfl⟩ : ∃ (x : W n) (b : Bool), v = Fin.snoc (α := fun _ => Bool) x b :=
      ⟨Fin.init v,v (Fin.last n),(Fin.snoc_init_self v).symm⟩
    let s := initW (Fin.snoc (α := fun _ => Bool) x b) δ
    have ho (t : W (n+1+3+0)) (k) (hk : ¬∃ i, rotW n i = k) : s k = t k :=
      (hk (Finite.surjective_of_injective (rotWInj n) k)).elim
    have h : front f (prepend b x) = prepend b (if b then f x else x) := by simp [front,prepend]
    have H := hc (prepend b x) trivial δ
    rw [h] at H
    have R := routeRun _ (rotWInj n) s _ _ _ H
    erw [overlayEq _ _ _ _ (rotRead b x δ) (ho _),
        overlayEq _ _ _ _ (rotRead b (if b then f x else x) δ) (ho _)] at R
    simp only [back,Fin.init_snoc,Fin.snoc_last]
    exact R
private abbrev Scan := ∀ n : ℕ, W n → Bool → W n → W n
private def trigger (F : Scan) (m : W n) (x : W (n+1)) :=
  prepend (x 0) (F n m (x 0) (Fin.tail x))
private def toggle (k : Bool) (x : W (n+1)) :=
  prepend (x 0 ^^ k) (Fin.tail x)
private lemma xorP (b k : Bool) (x : W n) :
    xorWire (prepend b x) 0 k = prepend (b ^^ k) x := by
  funext i
  cases i using Fin.cases <;> simp [xorWire,prepend,Fin.succ_ne_zero]
private lemma fixRun (k : Bool) (f : W (n+1) → W (n+1)) (v : W (n+2)) (δ : W 0) :
    evalCircuit (pulse (some 0) k (0 : Fin (n+1+3+0)).succ) (initW (front f v) δ) =
      some (initW (front (toggle k ∘ f) v) δ) := by
  unfold front
  rw [initP,initP]
  cases b : v 0 <;> cases k <;> simp [pulse,evalCircuit,RGate.apply]
  · simp [prepend,xorWire]
  · simp [toggle,prepend]
  let x := f (Fin.tail v)
  change xorWire (prepend true (initW x δ)) (0 : Fin (n+1+3+0)).succ true =
    prepend true (initW (toggle true x) δ)
  obtain ⟨z,u,he⟩ : ∃ z u, x = prepend z u := ⟨x 0,Fin.tail x,(Fin.cons_self_tail x).symm⟩
  rw [he]
  have ht : toggle true (prepend z u) = prepend (z ^^ true) u := by simp [toggle,prepend]
  rw [ht,initP,initP,← xorP]
  unfold xorWire
  rw [updateP]
  rfl

private lemma activate {f : W (n+1) → W (n+1)} {B : ℝ} (k : Bool) (C : Circ (n+2+3+0))
    (ht : ∀ g ∈ C, dest g ≠ 0)
    (hc : Computes (a := 3) (e := 0) C (fun _ => True) (front f))
    (cost : (toffoliCount C : ℝ) ≤ B) :
    Both (n+1) (toggle k ∘ f) B := by
  apply extractBoth (C ++ pulse (some 0) k (0 : Fin (n+1+3+0)).succ)
  · intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact ht g h
    · cases k <;> simp [pulse] at h
      subst g
      exact Fin.succ_ne_zero (0 : Fin (n+1+3+0))
  · intro x _ δ
    exact chain (hc x trivial δ) (fixRun k f x δ)
  · simpa using cost

private def budget (K L : ℝ) (m : W n) :=
  2 * (n:ℝ) + L * (∑ i, if m i then (1:ℝ) else -1) + K
private lemma stepCost {K L : ℝ} (pos : ∀ n (m : W n), 0 ≤ budget K L m) (m : W (n+1)) :
    budget K L (Fin.tail m) ≤ budget K L m := by
  let s := if m 0 then (1:ℝ) else -1
  have h : 0 ≤ 2 + L*s := by
    by_contra! hn
    obtain ⟨d,hd⟩ := exists_nat_gt (K / -(2+L*s))
    have hh := (div_lt_iff₀ (by linarith : 0 < -(2+L*s))).mp hd
    have P := pos d (fun _ => m 0)
    simp [budget] at P
    unfold s at hh
    cases he : m 0 <;> simp [he] at P hh <;> linarith
  unfold budget
  rw [Fin.sum_univ_succ]
  simp only [Fin.tail,Nat.cast_add,Nat.cast_one]
  unfold s at h
  rw [mul_add L]; linarith!
private lemma prepSnoc (b z : Bool) (x : W d) :
    Fin.snoc (α := fun _ => Bool) (prepend b x) z =
      prepend b (Fin.snoc (α := fun _ => Bool) x z) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [prepend]
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases i using Fin.cases <;> simp [prepend, Fin.castSucc_succ]

private lemma idle {f : W n → W n} {g : W (n+1) → W (n+1)} {B B' : ℝ}
    (eq : ∀ b x, g (prepend b x) = prepend b (f x))
    (h : Both n f B) (hb : B ≤ B') : Both (n+1) g B' := by
  refine ⟨liftLow le_rfl le_rfl eq hb h.1,liftLow le_rfl le_rfl ?_ hb h.2⟩
  intro b x
  obtain ⟨z,c,rfl⟩ : ∃ (z : W n) (c : Bool), x = Fin.snoc (α := fun _ => Bool) z c :=
    ⟨Fin.init x,x (Fin.last n),(Fin.snoc_init_self x).symm⟩
  rw [← prepSnoc]
  simp only [back,Fin.init_snoc,Fin.snoc_last,eq]
  cases c <;> simp [prepSnoc]

private lemma base (f : W 0 → W 0) {B : ℝ} (h : 0 ≤ B) : Both 0 f B := by
  have he (x : W 0) : f x = x := funext fun i => Fin.elim0 i
  have hd (x : W 1) : back f x = x := by simp only [back,he,ite_self,Fin.snoc_init_self]
  constructor
  · refine ⟨[],fun x _ δ => ?_,by simpa [toffoliCount] using h⟩
    rw [he]; rfl
  · refine ⟨[],fun x _ δ => ?_,by simpa [toffoliCount] using h⟩
    rw [hd]; rfl
theorem solution :
    ∃ (K L : ℝ) (F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool),
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n : ℕ) (m : Fin n → Bool) (r : Bool),
      let B := 2 * (n : ℝ) + L * (∑ i, if m i then (1 : ℝ) else -1) + K
      Realizable n 3 0 (fun _ => True) (F n m r) (fun t => (t : ℝ) ≤ B) ∧
      Realizable (n+1) 3 0 (fun _ => True)
        (fun v => Fin.snoc (α := fun _ => Bool)
          (if v (Fin.last n) then F n m r (Fin.init v) else Fin.init v) (v (Fin.last n)))
        (fun t => (t : ℝ) ≤ B) := by
  obtain ⟨K,L,F,law,build⟩ := trigger_scan
  have pos (n : ℕ) (m : W n) : 0 ≤ budget K L m := by
    obtain ⟨C,_,_,h⟩ := build n m
    exact (Nat.cast_nonneg _).trans h
  refine ⟨K,L,F,law,?_⟩
  intro n m r
  change Both n (F n m r) (budget K L m)
  induction n with
  | zero => exact base _ (pos 0 m)
  | succ n ih =>
    have hb := stepCost pos m
    by_cases hm : m 0 = r
    · obtain ⟨C,ht,hc,cost⟩ := build n (Fin.tail m)
      have eq : F (n+1) m r = toggle r ∘ trigger F (Fin.tail m) := by
        funext x
        rw [law,hm]
        cases r <;> simp [toggle,trigger,prepend]
      rw [eq]
      refine activate r C ?_ ?_ (le_trans cost hb)
      · intro g hg
        specialize ht g hg
        cases g <;> exact ht
      · intro v _ δ
        have H := hc v trivial δ
        cases he : v 0 <;> simpa [front,trigger,prepend,he,Fin.cons_self_tail] using H
    · refine idle ?_ (ih (Fin.tail m)) hb
      intro b x
      rw [law]
      cases he : m 0 <;> cases r <;> simp_all [prepend]
