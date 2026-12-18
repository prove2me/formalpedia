-- Prove2me | solution 1 for QSpeedupDepth.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:27:21.847883+00:00
-- url     : https://prove2.me/submissions/64e8cb5c-4a9b-4521-b2ca-9af8cfdd4dd1

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Theorems.hex_33.hex_20.Thm_RadGauss_RiskBound_mcdiarmid_inequality

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open QSpeedupDepth

namespace L42

open MeasureTheory

/-- the uniform probability measure on `Bool` -/
noncomputable def μB : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure μB := by unfold μB; infer_instance

lemma μB_singleton (b : Bool) : μB {b} = 2⁻¹ := by
  unfold μB
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma P_singleton (N : ℕ) (x : Cube N) :
    Measure.pi (fun _ : Fin N => μB) {x} = (2⁻¹ : ENNReal) ^ N := by
  have : ({x} : Set (Cube N)) = Set.pi Set.univ (fun i => {x i}) := by
    ext y; simp [funext_iff]
  rw [this, Measure.pi_pi]
  simp [μB_singleton]

lemma P_set (N : ℕ) (S : Set (Cube N)) :
    (Measure.pi (fun _ : Fin N => μB) S).toReal = prX (fun x => x ∈ S) := by
  classical
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext; simp
  rw [hS, ← sum_measure_singleton]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [P_singleton]
  unfold prX
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.setOf_mem_eq]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

lemma P_integral (N : ℕ) (f : Cube N → ℝ) :
    ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μB)) = EX f := by
  rw [integral_fintype (Integrable.of_finite)]
  unfold EX
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.real, P_singleton, smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv, mul_comm]

lemma mcd_upper (N : ℕ) (f : Cube N → ℝ) (c : Fin N → ℝ)
    (hc : ∀ (i : Fin N) (x : Cube N) (a : Bool), |f x - f (Function.update x i a)| ≤ c i)
    (t : ℝ) (ht : 0 < t) :
    prX (fun x => t ≤ f x - EX f) ≤ Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have h := RadGauss.RiskBound.mcdiarmid_inequality N (fun _ => μB) f
    (Measurable.of_discrete) c hc t ht
  rw [P_integral] at h
  have h2 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h
  rw [P_set] at h2
  simpa using h2

lemma mcd_lower (N : ℕ) (f : Cube N → ℝ) (c : Fin N → ℝ)
    (hc : ∀ (i : Fin N) (x : Cube N) (a : Bool), |f x - f (Function.update x i a)| ≤ c i)
    (t : ℝ) (ht : 0 < t) :
    prX (fun x => t ≤ EX f - f x) ≤ Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hc' : ∀ (i : Fin N) (x : Cube N) (a : Bool),
      |(fun y => -f y) x - (fun y => -f y) (Function.update x i a)| ≤ c i := by
    intro i x a
    have := hc i x a
    simp only
    rw [show -f x - -f (Function.update x i a) = -(f x - f (Function.update x i a)) by ring, abs_neg]
    exact this
  have h := mcd_upper N (fun y => -f y) c hc' t ht
  have hE : EX (fun y => -f y) = -EX f := by
    unfold EX; rw [Finset.sum_neg_distrib, neg_div]
  rw [hE] at h
  have e : (fun x => t ≤ -f x - -EX f) = (fun x => t ≤ EX f - f x) := by
    funext x; congr 1; ring
  rw [e] at h
  exact h

end L42

namespace L42

variable {N t : ℕ}

/-- the input-independent pre-query state of a one-round algorithm -/
noncomputable def ψ0 (A : ParallelQueryAlg N t 1) : QState N t A.anc := A.U ⟨0, by norm_num⟩ A.init

/-- the (input-independent) query weight of index `i` -/
noncomputable def wt (A : ParallelQueryAlg N t 1) (i : Fin N) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => i ∈ qset b), ‖(ψ0 A) b‖ ^ 2

lemma psi_one (A : ParallelQueryAlg N t 1) (x : Cube N) : A.psi 1 x = ψ0 A := by
  unfold ParallelQueryAlg.psi
  rw [dif_pos ⟨le_refl 1, le_refl 1⟩]
  rfl

lemma final_one (A : ParallelQueryAlg N t 1) (x : Cube N) : A.finalState x = oracle x (ψ0 A) := by
  unfold ParallelQueryAlg.finalState
  rw [if_pos (le_refl 1), psi_one]

lemma W_eq (A : ParallelQueryAlg N t 1) (i : Fin N) (x : Cube N) : A.W i x = wt A i := by
  unfold ParallelQueryAlg.W
  rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
  unfold ParallelQueryAlg.w wt
  rw [psi_one]

lemma wt_nonneg (A : ParallelQueryAlg N t 1) (i : Fin N) : 0 ≤ wt A i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma norm_ψ0 (A : ParallelQueryAlg N t 1) : ‖ψ0 A‖ = 1 := by
  unfold ψ0; rw [LinearIsometryEquiv.norm_map]; exact A.init_norm

lemma sum_sq_ψ0 (A : ParallelQueryAlg N t 1) : ∑ b, ‖(ψ0 A) b‖ ^ 2 = 1 := by
  have h := norm_ψ0 A
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  exact h

lemma card_qset {anc : ℕ} (b : QBasis N t anc) : (qset b).card ≤ t := by
  unfold qset
  exact le_trans Finset.card_image_le (by simp)

lemma sum_wt (A : ParallelQueryAlg N t 1) : ∑ i, wt A i ≤ t := by
  unfold wt
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have : ∀ b : QBasis N t A.anc, (∑ i : Fin N, if i ∈ qset b then ‖(ψ0 A) b‖ ^ 2 else 0) ≤
      t * ‖(ψ0 A) b‖ ^ 2 := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have : (Finset.univ.filter (fun i => i ∈ qset b)) = qset b := by ext; simp
    rw [this]; exact_mod_cast card_qset b
  calc _ ≤ ∑ b : QBasis N t A.anc, (t : ℝ) * ‖(ψ0 A) b‖ ^ 2 := Finset.sum_le_sum (fun b _ => this b)
    _ = t := by rw [← Finset.mul_sum, sum_sq_ψ0, mul_one]

lemma phase_norm {anc : ℕ} (x : Cube N) (b : QBasis N t anc) : ‖phase x b‖ = 1 := by
  unfold phase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j _
  split_ifs <;> simp

lemma phase_eq {anc : ℕ} (x y : Cube N) (b : QBasis N t anc) (h : ∀ i ∈ qset b, x i = y i) :
    phase x b = phase y b := by
  unfold phase
  apply Finset.prod_congr rfl
  intro j _
  have : x (b.1 j).1 = y (b.1 j).1 := h _ (by unfold qset; simp)
  rw [this]

lemma oracle_apply {anc : ℕ} (x : Cube N) (v : QState N t anc) (b : QBasis N t anc) :
    (oracle x v) b = phase x b * v b := rfl

lemma oracle_norm {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [oracle_apply, norm_mul, phase_norm, one_mul]

lemma oracle_diff_sq (A : ParallelQueryAlg N t 1) (x y : Cube N) :
    ‖oracle x (ψ0 A) - oracle y (ψ0 A)‖ ^ 2 ≤ 4 * ∑ i ∈ delta x y, wt A i := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hb : ∀ b : QBasis N t A.anc, ‖(oracle x (ψ0 A) - oracle y (ψ0 A)) b‖ ^ 2 ≤
      4 * ∑ i ∈ delta x y, (if i ∈ qset b then ‖(ψ0 A) b‖ ^ 2 else 0) := by
    intro b
    rw [PiLp.sub_apply, oracle_apply, oracle_apply, ← sub_mul, norm_mul, mul_pow]
    by_cases hq : ∃ i ∈ delta x y, i ∈ qset b
    · obtain ⟨i, hi, hiq⟩ := hq
      have h1 : ‖phase x b - phase y b‖ ≤ 2 := by
        calc ‖phase x b - phase y b‖ ≤ ‖phase x b‖ + ‖phase y b‖ := norm_sub_le _ _
          _ = 2 := by rw [phase_norm, phase_norm]; norm_num
      have h2 : ‖phase x b - phase y b‖ ^ 2 ≤ 4 := by
        have := norm_nonneg (phase x b - phase y b)
        nlinarith
      have h3 : ‖(ψ0 A) b‖ ^ 2 ≤ ∑ i ∈ delta x y, (if i ∈ qset b then ‖(ψ0 A) b‖ ^ 2 else 0) := by
        have := Finset.single_le_sum (f := fun i => if i ∈ qset b then ‖(ψ0 A) b‖ ^ 2 else 0)
          (fun i _ => by split_ifs <;> positivity) hi
        simpa [hiq] using this
      calc ‖phase x b - phase y b‖ ^ 2 * ‖(ψ0 A) b‖ ^ 2 ≤ 4 * ‖(ψ0 A) b‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ _ := by linarith
    · push_neg at hq
      have : phase x b = phase y b := by
        apply phase_eq
        intro i hi
        by_contra hne
        have : i ∈ delta x y := by unfold delta; simp [hne]
        exact hq i this hi
      rw [this, sub_self, norm_zero]
      have : 0 ≤ ∑ i ∈ delta x y, (if i ∈ qset b then ‖(ψ0 A) b‖ ^ 2 else 0) :=
        Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      linarith
  calc ∑ b, ‖(oracle x (ψ0 A) - oracle y (ψ0 A)) b‖ ^ 2
      ≤ ∑ b : QBasis N t A.anc, 4 * ∑ i ∈ delta x y, (if i ∈ qset b then ‖(ψ0 A) b‖ ^ 2 else 0) :=
        Finset.sum_le_sum (fun b _ => hb b)
    _ = 4 * ∑ i ∈ delta x y, wt A i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        unfold wt
        rw [Finset.sum_filter]

lemma acc_lip (A : ParallelQueryAlg N t 1) (x y : Cube N) :
    |A.acc x - A.acc y| ≤ 4 * Real.sqrt (∑ i ∈ delta x y, wt A i) := by
  unfold ParallelQueryAlg.acc
  rw [final_one, final_one]
  set u := oracle x (ψ0 A)
  set v := oracle y (ψ0 A)
  have hu : ‖u‖ = 1 := by rw [oracle_norm, norm_ψ0]
  have hv : ‖v‖ = 1 := by rw [oracle_norm, norm_ψ0]
  have hMu : ‖A.M0 u‖ ≤ 1 := hu ▸ A.M0_contr u
  have hMv : ‖A.M0 v‖ ≤ 1 := hv ▸ A.M0_contr v
  have hd : ‖A.M0 u - A.M0 v‖ ≤ ‖u - v‖ := by
    rw [← map_sub]; exact A.M0_contr _
  have hsq : ‖u - v‖ ≤ 2 * Real.sqrt (∑ i ∈ delta x y, wt A i) := by
    have h := oracle_diff_sq A x y
    have h0 : 0 ≤ ∑ i ∈ delta x y, wt A i := Finset.sum_nonneg (fun i _ => wt_nonneg A i)
    rw [show (2 : ℝ) * Real.sqrt (∑ i ∈ delta x y, wt A i) = Real.sqrt (4 * ∑ i ∈ delta x y, wt A i) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.le_sqrt_of_sq_le h
  have htri : |‖A.M0 u‖ - ‖A.M0 v‖| ≤ ‖A.M0 u - A.M0 v‖ := abs_norm_sub_norm_le _ _
  have h0u := norm_nonneg (A.M0 u)
  have h0v := norm_nonneg (A.M0 v)
  rw [show ‖A.M0 u‖ ^ 2 - ‖A.M0 v‖ ^ 2 = (‖A.M0 u‖ - ‖A.M0 v‖) * (‖A.M0 u‖ + ‖A.M0 v‖) by ring,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ ‖A.M0 u‖ + ‖A.M0 v‖)]
  calc |‖A.M0 u‖ - ‖A.M0 v‖| * (‖A.M0 u‖ + ‖A.M0 v‖) ≤ ‖u - v‖ * 2 := by
        apply mul_le_mul (htri.trans hd) (by linarith) (by positivity) (norm_nonneg _)
    _ ≤ 2 * Real.sqrt (∑ i ∈ delta x y, wt A i) * 2 := by linarith
    _ = 4 * Real.sqrt (∑ i ∈ delta x y, wt A i) := by ring

end L42

namespace L42

attribute [local instance] Classical.propDecidable

variable {N t : ℕ}

/-- weighted Hamming distance to the accepting set -/
noncomputable def hdist (A : ParallelQueryAlg N t 1) (x : Cube N) : ℝ :=
  if h : (Finset.univ.filter (fun y => y ∈ A.AccSet)).Nonempty then
    (Finset.univ.filter (fun y => y ∈ A.AccSet)).inf' h (fun y => ∑ i ∈ delta x y, wt A i)
  else 0

lemma sum_delta_eq (A : ParallelQueryAlg N t 1) (x y : Cube N) :
    ∑ i ∈ delta x y, wt A i = ∑ i, if x i ≠ y i then wt A i else 0 := by
  unfold delta; rw [Finset.sum_filter]

lemma sum_delta_update (A : ParallelQueryAlg N t 1) (x y : Cube N) (i : Fin N) (a : Bool) :
    |∑ j ∈ delta x y, wt A j - ∑ j ∈ delta (Function.update x i a) y, wt A j| ≤ wt A i := by
  rw [sum_delta_eq, sum_delta_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self]
    have := wt_nonneg A i
    split_ifs <;> simp [abs_of_nonneg this] <;> linarith
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro h; simp at h

lemma inf'_lip {β : Type} (s : Finset β) (h : s.Nonempty) (g g' : β → ℝ) (c : ℝ)
    (hgc : ∀ y ∈ s, |g y - g' y| ≤ c) : |s.inf' h g - s.inf' h g'| ≤ c := by
  obtain ⟨y1, hy1, e1⟩ := Finset.exists_mem_eq_inf' h g
  obtain ⟨y2, hy2, e2⟩ := Finset.exists_mem_eq_inf' h g'
  have a1 : s.inf' h g ≤ g y2 := Finset.inf'_le _ hy2
  have a2 : s.inf' h g' ≤ g' y1 := Finset.inf'_le _ hy1
  have b1 := hgc y1 hy1
  have b2 := hgc y2 hy2
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith

lemma hdist_lip (A : ParallelQueryAlg N t 1) (i : Fin N) (x : Cube N) (a : Bool) :
    |hdist A x - hdist A (Function.update x i a)| ≤ wt A i := by
  unfold hdist
  split_ifs with h
  · exact inf'_lip _ h _ _ _ (fun y _ => sum_delta_update A x y i a)
  · simp [wt_nonneg]

lemma hdist_nonneg (A : ParallelQueryAlg N t 1) (x : Cube N) : 0 ≤ hdist A x := by
  unfold hdist
  split_ifs with h
  · apply Finset.le_inf'
    intro y _
    exact Finset.sum_nonneg (fun i _ => wt_nonneg A i)
  · exact le_refl 0

lemma hdist_acc (A : ParallelQueryAlg N t 1) (x : Cube N) (hx : x ∈ A.AccSet) : hdist A x = 0 := by
  apply le_antisymm _ (hdist_nonneg A x)
  unfold hdist
  have hmem : x ∈ Finset.univ.filter (fun y => y ∈ A.AccSet) := by simp [hx]
  rw [dif_pos ⟨x, hmem⟩]
  refine le_trans (Finset.inf'_le _ hmem) ?_
  have : delta x x = ∅ := by unfold delta; simp
  rw [this, Finset.sum_empty]

lemma hdist_rej (A : ParallelQueryAlg N t 1) (x : Cube N) (hx : x ∈ A.RejSet)
    (hne : (Finset.univ.filter (fun y => y ∈ A.AccSet)).Nonempty) : 1 / 144 ≤ hdist A x := by
  unfold hdist
  rw [dif_pos hne]
  apply Finset.le_inf'
  intro y hy
  have hyA : y ∈ A.AccSet := by simpa using hy
  have h1 : (2 / 3 : ℝ) ≤ A.acc y := hyA
  have h2 : A.acc x ≤ (1 / 3 : ℝ) := hx
  have h3 := acc_lip A y x
  have h4 : (1 / 3 : ℝ) ≤ 4 * Real.sqrt (∑ i ∈ delta y x, wt A i) := by
    rw [abs_le] at h3; linarith [h3.2]
  have h5 : ∑ i ∈ delta y x, wt A i = ∑ i ∈ delta x y, wt A i := by
    unfold delta; congr 1; ext i; simp [eq_comm]
  rw [← h5]
  have h0 : 0 ≤ ∑ i ∈ delta y x, wt A i := Finset.sum_nonneg (fun i _ => wt_nonneg A i)
  have h6 : (1 / 12 : ℝ) ≤ Real.sqrt (∑ i ∈ delta y x, wt A i) := by linarith
  have h7 := Real.sq_sqrt h0
  nlinarith [Real.sqrt_nonneg (∑ i ∈ delta y x, wt A i)]

end L42

namespace L42

attribute [local instance] Classical.propDecidable

lemma prX_mono {N : ℕ} (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by simp at hx ⊢; exact h x hx)

lemma prX_pos {N : ℕ} (P : Cube N → Prop) (h : 0 < prX P) : ∃ x, P x := by
  unfold prX at h
  by_contra hc
  push_neg at hc
  have : Finset.univ.filter P = ∅ := by
    ext x; simp [hc x]
  rw [this] at h; simp at h

lemma prX_le_one {N : ℕ} (P : Cube N → Prop) : prX P ≤ 1 := by
  unfold prX
  rw [div_le_one (by positivity)]
  have := Finset.card_filter_le (Finset.univ : Finset (Cube N)) P
  have h2 : (Finset.univ : Finset (Cube N)).card = 2 ^ N := by simp
  rw [h2] at this
  exact_mod_cast this

end L42

open L42 in
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ), 1 ≤ t → ∀ A : ParallelQueryAlg N t 1,
    0 < A.deltaAR → ∃ i : Fin N, ∀ x : Cube N,
      c / ((t : ℝ) * (1 + Real.log (1 / A.deltaAR))) ≤ A.W i x := by
  classical
  refine ⟨(1 / 144) ^ 2 / 2, by norm_num, ?_⟩
  intro N t ht A hδ
  set δ := A.deltaAR with hδdef
  have hpA : δ ≤ prSet A.AccSet := min_le_left _ _
  have hpR : δ ≤ prSet A.RejSet := min_le_right _ _
  obtain ⟨x0, hx0⟩ := prX_pos _ (lt_of_lt_of_le hδ hpA)
  obtain ⟨y0, hy0⟩ := prX_pos _ (lt_of_lt_of_le hδ hpR)
  have hne : (Finset.univ.filter (fun y => y ∈ A.AccSet)).Nonempty := ⟨x0, by simp [hx0]⟩
  set s : ℝ := 1 / 144 with hs
  -- the total squared weight is positive
  set S2 := ∑ i, wt A i ^ 2 with hS2
  have hS2pos : 0 < S2 := by
    rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (wt A i)) : 0 ≤ S2).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ i, wt A i = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (wt A i))).mp h.symm i
          (Finset.mem_univ _)
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have h1 := hdist_rej A y0 hy0 hne
      have h2 : hdist A y0 ≤ ∑ i ∈ delta y0 x0, wt A i := by
        unfold hdist
        rw [dif_pos hne]
        exact Finset.inf'_le _ (by simp [hx0])
      simp [hz] at h2
      linarith
  -- an index of maximal weight
  have hNne : Nonempty (Fin N) := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    have : S2 = 0 := by rw [hS2]; exact Finset.sum_of_isEmpty _
    linarith
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (wt A)
    Finset.univ_nonempty
  refine ⟨i0, fun x => ?_⟩
  rw [W_eq]
  set γm := wt A i0 with hγm
  have hS2le : S2 ≤ γm * t := by
    calc S2 = ∑ i, wt A i * wt A i := by rw [hS2]; congr 1; ext i; ring
      _ ≤ ∑ i, γm * wt A i := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ _)) (wt_nonneg A i))
      _ = γm * ∑ i, wt A i := by rw [Finset.mul_sum]
      _ ≤ γm * t := mul_le_mul_of_nonneg_left (sum_wt A) (wt_nonneg A i0)
  -- concentration of the distance function
  set f := hdist A with hf
  have hc : ∀ (i : Fin N) (x : Cube N) (a : Bool), |f x - f (Function.update x i a)| ≤ wt A i :=
    fun i x a => hdist_lip A i x a
  set E := EX f with hE
  have hf0 : ∀ x, 0 ≤ f x := hdist_nonneg A
  have hE0 : 0 ≤ E := by
    rw [hE]; unfold EX; exact div_nonneg (Finset.sum_nonneg (fun x _ => hf0 x)) (by positivity)
  have hEpos : 0 < E := by
    rcases hE0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hsum : ∑ x, f x = 0 := by
        have : E * 2 ^ N = ∑ x, f x := by rw [hE]; unfold EX; field_simp
        rw [← this, ← h, zero_mul]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hf0 x)).mp hsum y0 (Finset.mem_univ _)
      have h1 := hdist_rej A y0 hy0 hne
      rw [hf] at this
      linarith
  have hAcc : prSet A.AccSet ≤ Real.exp (-2 * E ^ 2 / S2) := by
    refine le_trans (prX_mono _ (fun x => E ≤ EX f - f x) ?_) (mcd_lower N f (wt A) hc E hEpos)
    intro x hx
    have : f x = 0 := hdist_acc A x hx
    rw [this, ← hE]; linarith
  have hδ1 : δ ≤ 1 := le_trans hpA (prX_le_one _)
  have key : δ ^ 2 ≤ Real.exp (-(s ^ 2) / S2) := by
    by_cases hEs : s ≤ E
    · have h1 : Real.exp (-2 * E ^ 2 / S2) ≤ Real.exp (-(s ^ 2) / S2) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hS2pos.le
        have : s ^ 2 ≤ E ^ 2 := by
          have : (0 : ℝ) ≤ s := by rw [hs]; norm_num
          nlinarith
        nlinarith
      calc δ ^ 2 ≤ δ := by nlinarith
        _ ≤ prSet A.AccSet := hpA
        _ ≤ _ := hAcc
        _ ≤ _ := h1
    · rw [not_le] at hEs
      have hRej : prSet A.RejSet ≤ Real.exp (-2 * (s - E) ^ 2 / S2) := by
        refine le_trans (prX_mono _ (fun x => s - E ≤ f x - EX f) ?_)
          (mcd_upper N f (wt A) hc (s - E) (by linarith))
        intro x hx
        have := hdist_rej A x hx hne
        rw [hf, ← hE]; rw [hs] at *; linarith
      calc δ ^ 2 = δ * δ := by ring
        _ ≤ prSet A.AccSet * prSet A.RejSet :=
            mul_le_mul hpA hpR hδ.le (le_trans hδ.le hpA)
        _ ≤ Real.exp (-2 * E ^ 2 / S2) * Real.exp (-2 * (s - E) ^ 2 / S2) :=
            mul_le_mul hAcc hRej (le_trans hδ.le hpR) (Real.exp_pos _).le
        _ = Real.exp (-2 * E ^ 2 / S2 + -2 * (s - E) ^ 2 / S2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(s ^ 2) / S2) := by
            apply Real.exp_le_exp.mpr
            rw [← add_div]
            apply div_le_div_of_nonneg_right _ hS2pos.le
            nlinarith [sq_nonneg (2 * E - s)]
  -- take logarithms
  have hlog : s ^ 2 / S2 ≤ 2 * Real.log (1 / δ) := by
    have h1 : Real.log (δ ^ 2) ≤ -(s ^ 2) / S2 := by
      have := Real.log_le_log (by positivity) key
      rwa [Real.log_exp] at this
    rw [Real.log_pow] at h1
    rw [one_div, Real.log_inv]
    have : -(s ^ 2) / S2 = -(s ^ 2 / S2) := by ring
    push_cast at h1
    linarith
  have hL0 : 0 ≤ Real.log (1 / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]; linarith
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hden : 0 < (t : ℝ) * (1 + Real.log (1 / δ)) := by positivity
  rw [div_le_iff₀ hden]
  have h1 : s ^ 2 ≤ 2 * Real.log (1 / δ) * S2 := by
    rw [div_le_iff₀ hS2pos] at hlog; linarith
  have hγ0 : 0 ≤ γm := wt_nonneg A i0
  have h2 : 2 * Real.log (1 / δ) * S2 ≤ 2 * Real.log (1 / δ) * (γm * t) :=
    mul_le_mul_of_nonneg_left hS2le (by positivity)
  have h3 : 2 * Real.log (1 / δ) * (γm * t) ≤ 2 * (1 + Real.log (1 / δ)) * (γm * t) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  rw [hs] at h1
  nlinarith
