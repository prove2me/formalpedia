-- Prove2me | solution 1 for DenserPlanarSC.lemma_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T03:40:34.883661+00:00
-- url     : https://prove2.me/submissions/72611e4a-38a9-43b1-ab58-c4196018733c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs
import Theorems.hex_ca.hex_23.Thm_DenserPlanarSC_odd_add_low_toffoli
import Theorems.hex_bb.hex_95.Thm_DenserPlanarSC_odd_add_three_clean
import Theorems.hex_2b.hex_3c.Thm_DenserPlanarSC_odd_add_two_clean
import Theorems.hex_07.hex_3d.Thm_DenserPlanarSC_odd_add_one_dirty

set_option autoImplicit false

noncomputable section
open DenserPlanarSC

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

private lemma lowAdd (n y : ℕ) (b : Bool) (x : W n) :
    addConstMap (n+1) (2*y) (prepend b x) = prepend b (addConstMap n y x) := by
  have h : bitsToNat (prepend b x) + 2*y = Nat.bit b (bitsToNat x + y) := by
    unfold bitsToNat prepend
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero]
    have aux (i : Fin n) : (if x i then 2^i.val * 2 else 0) =
        (if x i then 2^i.val else 0) * 2 := by split <;> simp
    simp_rw [aux, ← Finset.sum_mul]
    cases b <;> simp <;> ring
  unfold addConstMap
  rw [h]
  funext i
  cases i using Fin.cases <;> simp [prepend,natToBits,Nat.testBit_bit_succ]

private lemma prepSnoc (b z : Bool) (x : W d) :
    Fin.snoc (α := fun _ => Bool) (prepend b x) z =
      prepend b (Fin.snoc (α := fun _ => Bool) x z) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [prepend]
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases i using Fin.cases <;> simp [prepend, Fin.castSucc_succ]

private lemma lowCtrl (n y : ℕ) (b : Bool) (x : W (n+1)) :
    ctrlAddConstMap (n+1) (2*y) (prepend b x) = prepend b (ctrlAddConstMap n y x) := by
  obtain ⟨z,c,rfl⟩ : ∃ (z : W n) (c : Bool), x = Fin.snoc (α := fun _ => Bool) z c :=
    ⟨Fin.init x, x (Fin.last n), (Fin.snoc_init_self x).symm⟩
  rw [← prepSnoc]
  simp only [ctrlAddConstMap,Fin.init_snoc,Fin.snoc_last]
  rw [show (if c then 2*y else 0) = 2 * (if c then y else 0) by cases c <;> simp]
  exact (congrArg (fun r : W (n+1) => Fin.snoc (α := fun _ => Bool) r c)
    (lowAdd n (if c then y else 0) b z)).trans (prepSnoc _ _ _)

private lemma extendOdd (a e : ℕ → ℕ) (ha : Monotone a) (he : Monotone e)
    (B D : ℕ → ℝ) (hB : Monotone B) (hD : Monotone D)
    (a' : ℕ → ℕ) (ha' : Monotone a')
    (oddCase : ∀ n y : ℕ, 1 ≤ y → y < 2^n → Odd y →
      Fits n (a n) (e n) (addConstMap n y) (B n) ∧
      Fits (n+1) (a' n) (e n) (ctrlAddConstMap n y) (D n)) :
    ∀ n y : ℕ, 1 ≤ y → y < 2^n →
      Fits n (a n) (e n) (addConstMap n y) (B n) ∧
      Fits (n+1) (a' n) (e n) (ctrlAddConstMap n y) (D n) := by
  intro n
  induction n with
  | zero => intro y hy h; simp at h; omega
  | succ n ih =>
    intro y hy h
    rcases Nat.even_or_odd y with ⟨z,hz⟩|ho
    · rw [← two_mul] at hz
      subst y
      rw [pow_succ] at h
      obtain ⟨hu,hc⟩ := ih z (by omega) (by omega)
      have le := Nat.le_succ n
      exact ⟨liftLow (ha le) (he le) (lowAdd n z) (hB le) hu,
        liftLow (ha' le) (he le) (lowCtrl n z) (hD le) hc⟩
    · exact oddCase _ _ hy h ho

private lemma padCount (hd : 0 < d) (ha : 2 ≤ a) (f : W d → W d)
    (C : List (RGate (d+a+e))) (hc : Computes C (fun _ => True) f) (k : ℕ) :
    ∃ C' : List (RGate (d+a+e)), Computes C' (fun _ => True) f ∧
      toffoliCount C' = toffoliCount C + k := by
  let i := (Fin.natAdd d (⟨0,by omega⟩ : Fin a)).castAdd e
  let j := (Fin.natAdd d (⟨1,by omega⟩ : Fin a)).castAdd e
  let t := ((⟨0,hd⟩ : Fin d).castAdd a).castAdd e
  have hn : i ≠ j ∧ i ≠ t ∧ j ≠ t := by
    refine ⟨?_,?_,?_⟩ <;> intro h <;> have H := congrArg Fin.val h <;>
      simp [i,j,t] at H
    omega
  have hid (x : W d) (δ : W e) :
      (RGate.toffoli i j t).apply (layout x (fun _ : Fin a => false) δ) =
        some (layout x (fun _ : Fin a => false) δ) := by
    rw [RGate.apply, if_pos hn]
    have hi : layout x (fun _ : Fin a => false) δ i = false := by simp only [layout,i,Fin.append_left,Fin.append_right]
    simp [xorWire,hi]
  induction k with
  | zero => exact ⟨C,hc,rfl⟩
  | succ k ih =>
    obtain ⟨L,hL,hk⟩ := ih
    refine ⟨RGate.toffoli i j t :: L,?_,?_⟩
    · intro x hx δ
      simp only [evalCircuit,List.foldl_cons,Option.bind_some,hid]
      exact hL x hx δ
    · unfold toffoliCount at *
      simp [hk,Nat.add_assoc]

private lemma padded (hd : 0 < d) (ha : 2 ≤ a) {f : W d → W d}
    (N : ℕ) {K : ℝ} (hk : 0 ≤ K) (h : Fits d a e f (N + K)) :
    Realizable d a e (fun _ => True) f (fun t => |(t:ℝ) - N| ≤ K) := by
  obtain ⟨C,hc,ht⟩ := h
  obtain ⟨L,hL,hl⟩ := padCount hd ha f C hc (N - toffoliCount C)
  refine ⟨L,hL,?_⟩
  change |(toffoliCount L : ℝ) - N| ≤ K
  rw [hl,abs_le]
  rcases le_total (toffoliCount C) N with hle|hle
  · rw [Nat.add_sub_of_le hle]
    constructor <;> linarith
  · rw [Nat.sub_eq_zero_of_le hle, Nat.add_zero]
    have : (N:ℝ) ≤ toffoliCount C := by exact_mod_cast hle
    constructor <;> linarith

private def logCost (n : ℕ) := 8 * (n:ℝ) * (Real.logb 2 n - 2)
private lemma logMono : Monotone (fun n => max 0 (logCost n)) := by
  intro i j hij
  refine max_le (le_max_left _ _) ?_
  by_cases h : logCost i ≤ 0
  · exact h.trans (le_max_left _ _)
  have hi : 0 < (i:ℝ) := by
    by_contra! hi
    have : (i:ℝ) = 0 := le_antisymm hi (by positivity)
    simp [logCost,this] at h
  have hp : 0 ≤ Real.logb 2 i - 2 := by
    by_contra! hh
    exact h (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh.le)
  apply le_trans _ (le_max_right _ _)
  unfold logCost
  exact mul_le_mul (by gcongr) (by linarith [Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hi (show (i:ℝ) ≤ j by exact_mod_cast hij)]) hp (by positivity)

private lemma logGap (n : ℕ) (hn : 0 < n) : max 0 (logCost n) ≤ logCost n + 64 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine max_le ?_ (by linarith)
  unfold logCost
  by_cases h : (4:ℝ) ≤ n
  · have h2 : 2 ≤ Real.logb 2 n := by
      have h4 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by norm_num : (0:ℝ)<4) h
      rw [show (4:ℝ) = 2^2 by norm_num,Real.logb_pow,show Real.logb 2 2 = 1 by exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h4
      norm_num at h4
      exact h4
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h2)]
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hn')]

private lemma weaken {f : W d → W d} {B B' : ℝ} (h : Fits d a e f B)
    (le : B ≤ B') : Fits d a e f B' := by
  obtain ⟨C,hc,ht⟩ := h
  exact ⟨C,hc,ht.trans le⟩

private lemma sharp {f : W d → W d} {t : ℕ} :
    Fits d a e f t ↔ Realizable d a e (fun _ => True) f (fun k => k ≤ t) := by
  simp [Fits,Realizable]

private lemma linearCost (hd : 0 < d) (ha : 2 ≤ a) {f : W d → W d}
    {K L : ℝ} (hk : 0 ≤ K) (hl : L ≤ K) (p n : ℕ)
    (h : Fits d a e f ((p:ℝ)*n + L)) :
    Realizable d a e (fun _ => True) f (fun t => |(t:ℝ) - p * (n:ℝ)| ≤ K) := by
  have H := padded hd ha (p*n) hk (weaken h (B' := (↑(p*n : ℕ) : ℝ) + K)
    (by push_cast; linarith))
  simpa only [Nat.cast_mul] using H

theorem solution :
    ∃ K : ℝ, ∀ n y : ℕ, 1 ≤ y → y < 2 ^ n →
      (Realizable n (n - 3) 0 (fun _ => True) (addConstMap n y) (fun t => t ≤ n - 2) ∧
       Realizable n 3 0 (fun _ => True) (addConstMap n y)
         (fun t => |(t : ℝ) - 4 * n| ≤ K) ∧
       Realizable n 2 (n - 2) (fun _ => True) (addConstMap n y)
         (fun t => |(t : ℝ) - 3 * n| ≤ K) ∧
       Realizable n 0 1 (fun _ => True) (addConstMap n y)
         (fun t => (t : ℝ) ≤ 8 * n * (Real.logb 2 n - 2) + K)) ∧
      (Realizable (n + 1) (n - 1) 0 (fun _ => True) (ctrlAddConstMap n y) (fun t => t ≤ n - 1) ∧
       Realizable (n + 1) 3 0 (fun _ => True) (ctrlAddConstMap n y)
         (fun t => |(t : ℝ) - 4 * n| ≤ K) ∧
       Realizable (n + 1) 2 (n - 2) (fun _ => True) (ctrlAddConstMap n y)
         (fun t => |(t : ℝ) - 3 * n| ≤ K) ∧
       Realizable (n + 1) 0 1 (fun _ => True) (ctrlAddConstMap n y)
         (fun t => (t : ℝ) ≤ 8 * n * (Real.logb 2 n - 2) + K)) := by
  obtain ⟨U,hU⟩ := odd_add_three_clean
  obtain ⟨V,hV⟩ := odd_add_two_clean
  obtain ⟨L,hL⟩ := odd_add_one_dirty
  let K := max (max 0 U) (max V (L+64))
  have hk : 0 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hu : U ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hv : V ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : L+64 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K,?_⟩
  intro n y hy hn
  have hn0 : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    simp [hz] at hn
    omega
  have mono (k : ℕ) : Monotone (fun i : ℕ => i-k) := fun i j hij => Nat.sub_le_sub_right hij k
  have cm (k : ℕ) : Monotone (fun i : ℕ => ((i-k : ℕ):ℝ)) :=
    fun i j hij => Nat.cast_le.mpr (Nat.sub_le_sub_right hij k)
  obtain ⟨a1,c1⟩ := extendOdd _ (fun _ => 0) (mono 3) monotone_const _ _
    (cm 2) (cm 1) _ (mono 1) (by
      intro i z hz hi ho
      obtain ⟨u,v⟩ := odd_add_low_toffoli i z hz hi ho
      exact ⟨sharp.mpr u, sharp.mpr v⟩) n y hy hn
  obtain ⟨a2,c2⟩ := extendOdd (fun _ => 3) (fun _ => 0) monotone_const monotone_const
    (fun i => 4*i + U) (fun i => 4*i + U) (by intro i j hij; dsimp; gcongr)
    (by intro i j hij; dsimp; gcongr) (fun _ => 3) monotone_const hU n y hy hn
  obtain ⟨a3,c3⟩ := extendOdd (fun _ => 2) _ monotone_const (mono 2)
    (fun i => 3*i + V) (fun i => 3*i + V) (by intro i j hij; dsimp; gcongr)
    (by intro i j hij; dsimp; gcongr) (fun _ => 2) monotone_const hV n y hy hn
  have ml : Monotone (fun i => max 0 (logCost i) + L) :=
    fun i j hij => add_le_add_left (logMono hij) _
  obtain ⟨a4,c4⟩ := extendOdd (fun _ => 0) (fun _ => 1) monotone_const monotone_const
    _ _ ml ml (fun _ => 0) monotone_const (by
      intro i z hz hi ho
      obtain ⟨u,v⟩ := hL i z hz hi ho
      have h : logCost i + L ≤ max 0 (logCost i) + L := by gcongr; exact le_max_right _ _
      exact ⟨weaken u h, weaken v h⟩) n y hy hn
  have hlog : max 0 (logCost n) + L ≤ logCost n + K := by linarith [logGap n hn0]
  refine ⟨⟨sharp.mp a1,?_,?_,weaken a4 hlog⟩,⟨sharp.mp c1,?_,?_,weaken c4 hlog⟩⟩
  · simpa using linearCost hn0 (by decide : 2 ≤ 3) hk hu 4 n ((by simpa using a2) :
      Fits n 3 0 (addConstMap n y) ((4:ℕ)*(n:ℝ)+U))
  · simpa using linearCost hn0 (by decide : 2 ≤ 2) hk hv 3 n ((by simpa using a3) :
      Fits n 2 (n-2) (addConstMap n y) ((3:ℕ)*(n:ℝ)+V))
  · simpa using linearCost (Nat.succ_pos n) (by decide : 2 ≤ 3) hk hu 4 n ((by simpa using c2) :
      Fits (n+1) 3 0 (ctrlAddConstMap n y) ((4:ℕ)*(n:ℝ)+U))
  · simpa using linearCost (Nat.succ_pos n) (by decide : 2 ≤ 2) hk hv 3 n ((by simpa using c3) :
      Fits (n+1) 2 (n-2) (ctrlAddConstMap n y) ((3:ℕ)*(n:ℝ)+V))
