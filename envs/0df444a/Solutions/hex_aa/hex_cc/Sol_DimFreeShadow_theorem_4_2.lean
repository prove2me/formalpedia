-- Prove2me | solution 1 for DimFreeShadow.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:08:01.474073+00:00
-- url     : https://prove2.me/submissions/982b41b7-2f7f-46b6-9c44-5fffb81ac3d7

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_22.hex_da.Def_QAlgorithms_Papers_Independent_Dependency50_P21
import Definitions.hex_50.hex_fd.Def_WildeQIT_Recover_spectralFun
import Theorems.hex_90.hex_c5.Thm_WildeQIT_Recover_theorem_12_5_1
import Theorems.hex_20.hex_e3.Thm_WildeQIT_Recover_rotatedPetz_channel_completion
import Theorems.hex_77.hex_e1.Thm_QAlgorithms_Papers_Independent_Dependency50_P21_hirschmanDensities
import Theorems.hex_ef.hex_5d.Thm_OCB2012_exists_kraus_of_cj_posSemidef
import Theorems.hex_27.hex_da.Thm_FuchsThesis_Fidelity_eq_3_82

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P21 (IsSupported relativeEntropy fidelityPenalty
  rotatedPetz recovery)

namespace W46C

/-! ### Spectral functions -/

section spec

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spec_eq (f : ℝ → ℂ) (X : Matrix n n ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.spectralFunction f X =
      WildeQIT.Recover.spectralFun f X := rfl

theorem spectralFun_congr (f g : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (hfg : ∀ i, f (hX.eigenvalues i) = g (hX.eigenvalues i)) :
    WildeQIT.Recover.spectralFun f X = WildeQIT.Recover.spectralFun g X := by
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · subst h; exact hfg i
  · rfl

theorem cfc_eq_spectralFun (f : ℝ → ℝ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc f X = WildeQIT.Recover.spectralFun (fun x => (f x : ℂ)) X := by
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc]
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

theorem imaginaryPower_eq (X : Matrix n n ℂ) (t : ℝ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower X t =
      WildeQIT.Recover.supportPow X ((t : ℂ) * Complex.I) := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryPower
    WildeQIT.Recover.supportPow
  rw [spec_eq]
  congr 1
  funext x
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.imaginaryScalar
  split_ifs
  · rfl
  · congr 1; push_cast; ring

theorem sqrt_eq_supportPow (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = WildeQIT.Recover.supportPow X (1 / 2) := by
  rw [cfc_eq_spectralFun _ X hX.1]
  unfold WildeQIT.Recover.supportPow
  apply spectralFun_congr _ _ X hX.1
  intro i
  have h0 := hX.eigenvalues_nonneg i
  split_ifs with h
  · rw [h]; simp
  · have hpos : 0 < hX.1.eigenvalues i := lt_of_le_of_ne h0 (Ne.symm h)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    push_cast
    congr 1
    ring

theorem invsqrt_eq_supportPow (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc (fun x : ℝ => (Real.sqrt x)⁻¹) X = WildeQIT.Recover.supportPow X (-(1 / 2)) := by
  rw [cfc_eq_spectralFun _ X hX.1]
  unfold WildeQIT.Recover.supportPow
  apply spectralFun_congr _ _ X hX.1
  intro i
  have h0 := hX.eigenvalues_nonneg i
  split_ifs with h
  · rw [h]; simp
  · have hpos : 0 < hX.1.eigenvalues i := lt_of_le_of_ne h0 (Ne.symm h)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
    push_cast
    congr 1
    ring

end spec

end W46C

namespace W46C

/-! ### Channels -/

section chan

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A Kraus channel as a `QChannel`. -/
def toQ {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E) :
    WildeQIT.QChannel I J :=
  { ι := Fin m, K := E, complete := hE }

theorem toQ_apply {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (X : Matrix I I ℂ) : (toQ E hE).apply X = QAlgorithms.krausApply E X := rfl

theorem isChannel_of_Q (R : WildeQIT.QChannel J I) : QAlgorithms.IsChannel R.apply := by
  refine ⟨Fintype.card R.ι, fun j => R.K ((Fintype.equivFin R.ι).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← R.complete]
    exact (Equiv.sum_comp (Fintype.equivFin R.ι).symm (fun i => (R.K i)ᴴ * R.K i))
  · intro ρ
    unfold QAlgorithms.krausApply WildeQIT.QChannel.apply
    exact (Equiv.sum_comp (Fintype.equivFin R.ι).symm (fun i => R.K i * ρ * (R.K i)ᴴ)).symm

theorem kraus_psd {K : Type} [Fintype K] (E : K → Matrix J I ℂ) (X : Matrix I I ℂ)
    (hX : X.PosSemidef) : (QAlgorithms.krausApply E X).PosSemidef := by
  unfold QAlgorithms.krausApply
  exact Matrix.posSemidef_sum _ (fun j _ => hX.mul_mul_conjTranspose_same (E j))

theorem kraus_single_apply {K : Type} [Fintype K] (E : K → Matrix J I ℂ) (i j : I) (k l : J) :
    QAlgorithms.krausApply E (Matrix.single i j 1) k l = ∑ r, E r k i * star (E r l j) := by
  unfold QAlgorithms.krausApply
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have h1 : ∀ b, (E r * Matrix.single i j (1 : ℂ)) k b = if j = b then E r k i else 0 := by
    intro b
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply]
    by_cases hb : j = b
    · subst hb; simp
    · simp [hb]
  rw [Matrix.mul_apply]
  simp_rw [h1]
  simp [Matrix.conjTranspose_apply]

theorem sum3_comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_comm]

theorem channelAdjoint_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (X : Matrix J J ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint (QAlgorithms.krausApply E) X =
      WildeQIT.Recover.adjointMap (toQ E hE) X := by
  ext i j
  have lhs : QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint
      (QAlgorithms.krausApply E) X i j = ∑ k, ∑ l, ∑ r, star (E r k i) * E r l j * X k l := by
    simp only [QAlgorithms.Papers.Independent.Dependency50.P21.channelAdjoint]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [kraus_single_apply, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    simp [Complex.star_def]
  have rhs : WildeQIT.Recover.adjointMap (toQ E hE) X i j =
      ∑ k, ∑ l, ∑ r, star (E r k i) * E r l j * X k l := by
    unfold WildeQIT.Recover.adjointMap
    simp only [toQ, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [sum3_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro r _
    ring
  rw [lhs, rhs]

theorem petz_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (X : Matrix J J ℂ) :
    QAlgorithms.Papers.Independent.Dependency50.P21.petz σ (QAlgorithms.krausApply E) X =
      WildeQIT.Recover.petzMap σ (toQ E hE) X := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.petz WildeQIT.Recover.petzMap
  simp only
  rw [sqrt_eq_supportPow σ hσ, invsqrt_eq_supportPow _ (kraus_psd E σ hσ), channelAdjoint_eq E hE,
    toQ_apply]

theorem rotatedPetz_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (σ : Matrix I I ℂ) (hσ : σ.PosSemidef) (t : ℝ) (X : Matrix J J ℂ) :
    rotatedPetz σ (QAlgorithms.krausApply E) t X =
      WildeQIT.Recover.rotatedPetz σ (toQ E hE) t X := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.rotatedPetz
    WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU
  rw [imaginaryPower_eq, imaginaryPower_eq, imaginaryPower_eq, imaginaryPower_eq,
    petz_eq E hE σ hσ, toQ_apply]
  have e1 : ((-t : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := rfl
  have e2 : -(((-t : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by push_cast; ring
  have e3 : ((-t : ℝ) : ℂ) * Complex.I = -((t : ℂ) * Complex.I) := by push_cast; ring
  rw [e2, e3]

end chan

end W46C

namespace W46C

/-! ### Jensen's inequality for `Tr √·` -/

section jensen

variable {n : Type} [Fintype n] [DecidableEq n]

noncomputable def gTr (Y : Matrix n n ℂ) : ℝ := (CFC.sqrt Y).trace.re

theorem re_trace_mono {X Y : Matrix n n ℂ} (h : X ≤ Y) : X.trace.re ≤ Y.trace.re := by
  have h1 : (Y - X).PosSemidef := Matrix.le_iff.mp h
  have h2 := (Complex.nonneg_iff.mp h1.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at h2
  linarith

theorem gTr_concave : ConcaveOn ℝ (Set.Ici (0 : Matrix n n ℂ)) gTr := by
  have h := CFC.concaveOn_sqrt (A := Matrix n n ℂ)
  refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h2 := h.2 hx hy ha hb hab
  have h3 := re_trace_mono h2
  simp only [smul_eq_mul]
  unfold gTr
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul] at h3
  exact h3

theorem gTr_cont : ContinuousOn gTr (Set.Ici (0 : Matrix n n ℂ)) := by
  have h := CFC.continuousOn_sqrt (A := Matrix n n ℂ)
  have hc : Continuous (fun Y : Matrix n n ℂ => Y.trace.re) :=
    Complex.continuous_re.comp (continuous_id.matrix_trace)
  exact hc.comp_continuousOn h

theorem ici_closed : IsClosed (Set.Ici (0 : Matrix n n ℂ)) := isClosed_Ici

theorem jensen_hyp (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Matrix n n ℂ)
    (hc : ConcaveOn ℝ (Set.Ici (0 : Matrix n n ℂ)) gTr)
    (hcc : ContinuousOn gTr (Set.Ici (0 : Matrix n n ℂ)))
    (hcl : IsClosed (Set.Ici (0 : Matrix n n ℂ)))
    (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f μ) (hgi : Integrable (fun t => gTr (f t)) μ) :
    ∫ t, gTr (f t) ∂μ ≤ gTr (∫ t, f t ∂μ) :=
  hc.le_map_integral hcc hcl (Filter.Eventually.of_forall hf0) hfi hgi

theorem jensen_gTr (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → Matrix n n ℂ)
    (hf0 : ∀ t, 0 ≤ f t) (hfi : Integrable f μ) (hgi : Integrable (fun t => gTr (f t)) μ) :
    ∫ t, gTr (f t) ∂μ ≤ gTr (∫ t, f t ∂μ) :=
  jensen_hyp μ f gTr_concave gTr_cont ici_closed hf0 hfi hgi

end jensen

end W46C

namespace W46C

/-! ### The probability measure `β₀(t) dt` -/

section meas

open scoped ENNReal NNReal

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem betaZero_cont : Continuous betaZero := by
  unfold betaZero
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  have := Real.cosh_pos (Real.pi * t)
  positivity

theorem betaZero_nonneg (t : ℝ) : 0 ≤ betaZero t :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.1 t

theorem betaZero_int : Integrable betaZero :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.2.1

theorem betaZero_one : ∫ t : ℝ, betaZero t = 1 :=
  QAlgorithms.Papers.Independent.Dependency50.P21.hirschmanDensities.2.2.2.2

/-- `β₀(t) dt` as a measure. -/
noncomputable def μβ : Measure ℝ := volume.withDensity (fun t => ((betaZero t).toNNReal : ℝ≥0∞))

theorem betaZero_nn_meas : Measurable (fun t => (betaZero t).toNNReal) :=
  (betaZero_cont.measurable).real_toNNReal

instance : IsProbabilityMeasure μβ := by
  constructor
  unfold μβ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal betaZero_int
    (Filter.Eventually.of_forall betaZero_nonneg)
  rw [betaZero_one, ENNReal.ofReal_one] at h
  rw [show (fun t => ((betaZero t).toNNReal : ℝ≥0∞)) = fun t => ENNReal.ofReal (betaZero t) from rfl]
  exact h.symm

theorem integral_μβ (F : ℝ → ℂ) : ∫ t, F t ∂μβ = ∫ t, (betaZero t : ℂ) * F t := by
  unfold μβ
  rw [integral_withDensity_eq_integral_smul betaZero_nn_meas]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaZero_nonneg t), Complex.real_smul]

theorem integral_μβ_real (F : ℝ → ℝ) : ∫ t, F t ∂μβ = ∫ t, betaZero t * F t := by
  unfold μβ
  rw [integral_withDensity_eq_integral_smul betaZero_nn_meas]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (betaZero_nonneg t), smul_eq_mul]

end meas

/-! ### Matrix-valued integrals -/

section matint

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrix_eq_sum (M : Matrix n n ℂ) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [hi]
  · simp

theorem int_of_entries (μ : Measure ℝ) (f : ℝ → Matrix n n ℂ)
    (h : ∀ i j, Integrable (fun t => f t i j) μ) : Integrable f μ := by
  have e : f = fun t => ∑ i, ∑ j, f t i j • Matrix.single i j (1 : ℂ) := by
    funext t; exact matrix_eq_sum (f t)
  rw [e]
  refine integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ?_))
  exact (h i j).smul_const _

theorem integral_entry (μ : Measure ℝ) (f : ℝ → Matrix n n ℂ) (hf : Integrable f μ) (i j : n) :
    (∫ t, f t ∂μ) i j = ∫ t, f t i j ∂μ := by
  let L : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have := L.integral_comp_comm hf
  exact this.symm

end matint

end W46C

namespace W46C

/-! ### Bounded continuous matrix families -/

section bdd

variable {m m' m'' : Type} [Fintype m] [Fintype m'] [Fintype m''] [DecidableEq m]
  [DecidableEq m'] [DecidableEq m'']

/-- Entrywise bounded and continuous families of matrices. -/
def BC (F : ℝ → Matrix m m' ℂ) : Prop :=
  (∀ i j, Continuous fun t => F t i j) ∧ ∃ K : ℝ, ∀ t i j, ‖F t i j‖ ≤ K

theorem BC.const (A : Matrix m m' ℂ) : BC (fun _ : ℝ => A) := by
  refine ⟨fun i j => continuous_const, ?_⟩
  refine ⟨∑ i, ∑ j, ‖A i j‖, fun _ i j => ?_⟩
  have h1 : ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖ ≤ ∑ i', ∑ j', ‖A i' j'‖ :=
    Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
  linarith

theorem BC.mul {F : ℝ → Matrix m m' ℂ} {G : ℝ → Matrix m' m'' ℂ} (hF : BC F) (hG : BC G) :
    BC (fun t => F t * G t) := by
  obtain ⟨hFc, KF, hKF⟩ := hF
  obtain ⟨hGc, KG, hKG⟩ := hG
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ (fun k _ => (hFc i k).mul (hGc k j))
  · refine ⟨Fintype.card m' * (KF * KG), fun t i j => ?_⟩
    beta_reduce
    rw [Matrix.mul_apply]
    calc ‖∑ k, F t i k * G t k j‖ ≤ ∑ k, ‖F t i k * G t k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : m', KF * KG := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          exact mul_le_mul (hKF t i k) (hKG t k j) (norm_nonneg _) (le_trans (norm_nonneg _) (hKF t i k))
      _ = Fintype.card m' * (KF * KG) := by simp [Finset.sum_const, Finset.card_univ]

theorem BC.add {F G : ℝ → Matrix m m' ℂ} (hF : BC F) (hG : BC G) : BC (fun t => F t + G t) := by
  obtain ⟨hFc, KF, hKF⟩ := hF
  obtain ⟨hGc, KG, hKG⟩ := hG
  refine ⟨fun i j => ?_, KF + KG, fun t i j => ?_⟩
  · simp only [Matrix.add_apply]; exact (hFc i j).add (hGc i j)
  · beta_reduce
    rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hKF t i j) (hKG t i j))

theorem BC.sum {ι : Type} (s : Finset ι) (F : ι → ℝ → Matrix m m' ℂ) (h : ∀ k ∈ s, BC (F k)) :
    BC (fun t => ∑ k ∈ s, F k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BC.const (0 : Matrix m m' ℂ)
  | insert a s ha ih =>
    have e : (fun t => ∑ k ∈ insert a s, F k t) = fun t => F a t + ∑ k ∈ s, F k t := by
      funext t; rw [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem BC.conjT {F : ℝ → Matrix m m' ℂ} (hF : BC F) : BC (fun t => (F t)ᴴ) := by
  obtain ⟨hFc, K, hK⟩ := hF
  refine ⟨fun i j => ?_, K, fun t i j => ?_⟩
  · simp only [Matrix.conjTranspose_apply]; exact (hFc j i).star
  · beta_reduce
    rw [Matrix.conjTranspose_apply, norm_star]; exact hK t j i

theorem BC.spectralFun (X : Matrix m m ℂ) (c : ℝ → ℝ → ℂ) (hc : ∀ x, Continuous fun s => c s x)
    (hb : ∀ s x, ‖c s x‖ ≤ 1) :
    BC (fun s => WildeQIT.Recover.spectralFun (c s) X) := by
  by_cases hX : X.IsHermitian
  · have e : (fun s => WildeQIT.Recover.spectralFun (c s) X) = fun s =>
        (hX.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun i => c s (hX.eigenvalues i)) *
          (hX.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
      funext s; unfold WildeQIT.Recover.spectralFun; rw [dif_pos hX]
    rw [e]
    refine ((BC.const _).mul ⟨fun i j => ?_, 1, fun s i j => ?_⟩).mul (BC.const _)
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hc _
      · exact continuous_const
    · simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hb _ _
      · simp
  · have e : (fun s => WildeQIT.Recover.spectralFun (c s) X) = fun _ => (0 : Matrix m m ℂ) := by
      funext s; unfold WildeQIT.Recover.spectralFun; rw [dif_neg hX]
    rw [e]; exact BC.const _

theorem BC.supportPowI (X : Matrix m m ℂ) (a : ℝ) :
    BC (fun t : ℝ => WildeQIT.Recover.supportPow X (((a * t : ℝ) : ℂ) * Complex.I)) := by
  unfold WildeQIT.Recover.supportPow
  apply BC.spectralFun X (fun t x => if x = 0 then 0 else
    Complex.exp ((((a * t : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)))
  · intro x
    by_cases hx : x = 0
    · simp only [hx, if_true]; exact continuous_const
    · simp only [hx, if_false]; fun_prop
  · intro s x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, if_false]
      rw [Complex.norm_exp]
      have : ((((a * s : ℝ) : ℂ) * Complex.I) * (Real.log x : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [this, Real.exp_zero]

end bdd

end W46C

namespace W46C

section bcpetz

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem BC.adjointMap (N : WildeQIT.QChannel I J) {F : ℝ → Matrix J J ℂ} (hF : BC F) :
    BC (fun t => WildeQIT.Recover.adjointMap N (F t)) := by
  unfold WildeQIT.Recover.adjointMap
  exact BC.sum _ _ (fun i _ => ((BC.const _).mul hF).mul (BC.const _))

theorem BC_rotatedPetz (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (Y : Matrix J J ℂ) :
    BC (fun t : ℝ => WildeQIT.Recover.rotatedPetz τ N (t / 2) Y) := by
  have e : (fun t : ℝ => WildeQIT.Recover.rotatedPetz τ N (t / 2) Y) = fun t =>
      WildeQIT.Recover.supportPow τ ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) *
        (WildeQIT.Recover.supportPow τ (1 / 2) *
          WildeQIT.Recover.adjointMap N
            (WildeQIT.Recover.supportPow (N.apply τ) (-(1 / 2)) *
              (WildeQIT.Recover.supportPow (N.apply τ) ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) * Y *
                WildeQIT.Recover.supportPow (N.apply τ) ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I)) *
              WildeQIT.Recover.supportPow (N.apply τ) (-(1 / 2))) *
          WildeQIT.Recover.supportPow τ (1 / 2)) *
        WildeQIT.Recover.supportPow τ ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
    funext t
    unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    have e1 : (((-(t / 2) : ℝ)) : ℂ) * Complex.I = ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e2 : -((((-(t / 2) : ℝ)) : ℂ) * Complex.I) = ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e3 : (((t / 2 : ℝ)) : ℂ) * Complex.I = ((((1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have e4 : -((((t / 2 : ℝ)) : ℂ) * Complex.I) = ((((-1 / 2) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e2, e1, e4, e3]
  rw [e]
  refine ((BC.supportPowI τ _).mul ?_).mul (BC.supportPowI τ _)
  refine ((BC.const _).mul ?_).mul (BC.const _)
  refine BC.adjointMap N ?_
  refine ((BC.const _).mul ?_).mul (BC.const _)
  exact ((BC.supportPowI _ _).mul (BC.const _)).mul (BC.supportPowI _ _)

end bcpetz

end W46C

namespace W46C

/-! ### Spectral calculus identities -/

section specalg

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spectralFun_mul (f g : ℝ → ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun f X * WildeQIT.Recover.spectralFun g X =
      WildeQIT.Recover.spectralFun (fun x => f x * g x) X := by
  unfold WildeQIT.Recover.spectralFun
  rw [dif_pos hX, dif_pos hX, dif_pos hX]
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  calc U * Matrix.diagonal (fun i => f (hX.eigenvalues i)) * Uᴴ *
        (U * Matrix.diagonal (fun i => g (hX.eigenvalues i)) * Uᴴ)
      = U * Matrix.diagonal (fun i => f (hX.eigenvalues i)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => g (hX.eigenvalues i)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f (hX.eigenvalues i) * g (hX.eigenvalues i)) * Uᴴ := by
        rw [hUU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem spectralFun_id (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun (fun x => (x : ℂ)) X = X := by
  have h := cfc_eq_spectralFun (fun x => x) X hX
  rw [← h]
  exact cfc_id' ℝ X

theorem spectralFun_one (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.spectralFun (fun _ => (1 : ℂ)) X = 1 := by
  have h := cfc_eq_spectralFun (fun _ => (1 : ℝ)) X hX
  simp only [Complex.ofReal_one] at h
  rw [← h]
  exact cfc_const_one ℝ X

theorem supportProj_idem (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    WildeQIT.Recover.supportProj X * WildeQIT.Recover.supportProj X =
      WildeQIT.Recover.supportProj X := by
  unfold WildeQIT.Recover.supportProj
  rw [spectralFun_mul _ _ X hX]
  congr 1
  funext x
  split_ifs <;> simp

theorem supportProj_herm (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (WildeQIT.Recover.supportProj X).IsHermitian := by
  unfold WildeQIT.Recover.supportProj
  have h := cfc_eq_spectralFun (fun x => if x = 0 then 0 else 1) X hX
  have e : (fun x : ℝ => (((if x = 0 then 0 else 1 : ℝ)) : ℂ)) =
      fun x => if x = 0 then 0 else 1 := by
    funext x; split_ifs <;> simp
  rw [e] at h
  rw [← h]
  exact (cfc_predicate (fun x : ℝ => if x = 0 then 0 else 1) X : IsSelfAdjoint _)

/-- `X (1 - P) = 0` for `P` the support projection of `X`. -/
theorem mul_one_sub_supportProj (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X * (1 - WildeQIT.Recover.supportProj X) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  conv_lhs => rw [show X * WildeQIT.Recover.supportProj X =
    WildeQIT.Recover.spectralFun (fun x : ℝ => (x : ℂ)) X * WildeQIT.Recover.supportProj X by
      rw [spectralFun_id X hX]]
  unfold WildeQIT.Recover.supportProj
  rw [spectralFun_mul _ _ X hX]
  have e : (fun x : ℝ => (x : ℂ) * if x = 0 then 0 else 1) = fun x : ℝ => (x : ℂ) := by
    funext x; split_ifs with h <;> simp [h]
  rw [e, spectralFun_id X hX, sub_self]

theorem supp_of_PXP (P X : Matrix n n ℂ) (hP : P * P = P) (h : P * X * P = X) : P * X = X := by
  calc P * X = P * (P * X * P) := by rw [h]
    _ = (P * P) * X * P := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hP, h]

end specalg

end W46C

namespace W46C

/-! ### Channels: trace, positivity, supports, completions -/

section chanfacts

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem Q_trace (R : WildeQIT.QChannel J I) (X : Matrix J J ℂ) : (R.apply X).trace = X.trace := by
  unfold WildeQIT.QChannel.apply
  rw [Matrix.trace_sum]
  have : ∀ i, (R.K i * X * (R.K i)ᴴ).trace = ((R.K i)ᴴ * R.K i * X).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, R.complete, Matrix.one_mul]

theorem Q_psd (R : WildeQIT.QChannel J I) (X : Matrix J J ℂ) (hX : X.PosSemidef) :
    (R.apply X).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same (R.K i))

theorem supportProj_mul_of_supp (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : WildeQIT.Recover.SuppSubset A B) :
    WildeQIT.Recover.supportProj B * A = A := by
  set P := WildeQIT.Recover.supportProj B with hP
  have hBP : B * (1 - P) = 0 := mul_one_sub_supportProj B hB
  have hAP : A * (1 - P) = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : (1 - P) *ᵥ v ∈ LinearMap.ker (Matrix.toLin' B) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hBP, Matrix.zero_mulVec]
    have := h hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec] at this
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact this
  have hPh : (1 - P).IsHermitian := Matrix.isHermitian_one.sub (supportProj_herm B hB)
  have h2 : (1 - P) * A = 0 := by
    have := congrArg Matrix.conjTranspose hAP
    rw [Matrix.conjTranspose_mul, hPh.eq, hA.eq, Matrix.conjTranspose_zero] at this
    exact this
  rw [Matrix.sub_mul, Matrix.one_mul] at h2
  exact (sub_eq_zero.mp h2).symm

/-- The completed rotated Petz channel. -/
theorem completion (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J) (t : ℝ)
    (a0 : I) :
    ∃ R : WildeQIT.QChannel J I,
      (∀ Q : Matrix J J ℂ, R.apply Q = WildeQIT.Recover.rotatedPetz τ N t Q +
        Matrix.trace ((1 - WildeQIT.Recover.supportProj (N.apply τ)) * Q) •
          Matrix.single a0 a0 (1 : ℂ)) ∧
      (∀ Q : Matrix J J ℂ, WildeQIT.Recover.supportProj (N.apply τ) * Q = Q →
        R.apply Q = WildeQIT.Recover.rotatedPetz τ N t Q) := by
  obtain ⟨R, h1, -, h3⟩ := WildeQIT.Recover.rotatedPetz_channel_completion τ hτ N t a0
  exact ⟨R, h1, h3⟩

theorem rotatedPetz_trace (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) (hQ : WildeQIT.Recover.supportProj (N.apply τ) * Q = Q) :
    (WildeQIT.Recover.rotatedPetz τ N t Q).trace = Q.trace := by
  obtain ⟨R, -, h2⟩ := completion τ hτ N t a0
  rw [← h2 Q hQ, Q_trace]

theorem rotatedPetz_psd (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) (hQ : WildeQIT.Recover.supportProj (N.apply τ) * Q = Q)
    (hQp : Q.PosSemidef) :
    (WildeQIT.Recover.rotatedPetz τ N t Q).PosSemidef := by
  obtain ⟨R, -, h2⟩ := completion τ hτ N t a0
  rw [← h2 Q hQ]
  exact Q_psd R Q hQp

theorem completed_trace (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (N : WildeQIT.QChannel I J)
    (t : ℝ) (a0 : I) (Q : Matrix J J ℂ) :
    (WildeQIT.Recover.rotatedPetz τ N t Q +
        Matrix.trace ((1 - WildeQIT.Recover.supportProj (N.apply τ)) * Q) •
          Matrix.single a0 a0 (1 : ℂ)).trace = Q.trace := by
  obtain ⟨R, h1, -⟩ := completion τ hτ N t a0
  rw [← h1 Q, Q_trace]

end chanfacts

end W46C

namespace W46C

section rec

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem BC.int_beta {F : ℝ → Matrix I I ℂ} (hF : BC F) (i j : I) :
    Integrable (fun t => (betaZero t : ℂ) * F t i j) := by
  obtain ⟨hc, K, hK⟩ := hF
  have hb : Integrable (fun t => (betaZero t : ℂ)) := betaZero_int.ofReal
  exact hb.mul_bdd (c := K) (hc i j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hK t i j))

theorem BC.int_μβ {F : ℝ → Matrix I I ℂ} (hF : BC F) (i j : I) :
    Integrable (fun t => F t i j) μβ := by
  obtain ⟨hc, K, hK⟩ := hF
  exact Integrable.of_bound (hc i j).aestronglyMeasurable K
    (Filter.Eventually.of_forall (fun t => hK t i j))

theorem recovery_eq {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q : Matrix J J ℂ) (i j : I) :
    recovery τ (QAlgorithms.krausApply E) Q i j =
      ∫ t, (betaZero t : ℂ) * WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q i j := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.recovery
  simp only [rotatedPetz_eq E hE τ hτ]

theorem integral_beta_const (c : ℂ) : ∫ t, (betaZero t : ℂ) * c = c := by
  rw [integral_mul_const, integral_complex_ofReal, betaZero_one]
  simp

theorem recovery_trace_gen {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q : Matrix J J ℂ) :
    (recovery τ (QAlgorithms.krausApply E) Q).trace =
      ∫ t, (betaZero t : ℂ) * (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace := by
  have hF := BC_rotatedPetz τ (toQ E hE) Q
  rw [Matrix.trace]
  simp only [Matrix.diag, recovery_eq E hE τ hτ]
  rw [← integral_finset_sum _ (fun i _ => BC.int_beta hF i i)]
  apply integral_congr_ae
  filter_upwards with t
  rw [Matrix.trace, Finset.mul_sum]
  rfl

theorem recovery_trace {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) (Q : Matrix J J ℂ)
    (hQ : WildeQIT.Recover.supportProj ((toQ E hE).apply τ) * Q = Q) :
    (recovery τ (QAlgorithms.krausApply E) Q).trace = Q.trace := by
  rw [recovery_trace_gen E hE τ hτ]
  have htr : ∀ t : ℝ, (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace = Q.trace :=
    fun t => rotatedPetz_trace τ hτ (toQ E hE) (t / 2) a0 Q hQ
  simp_rw [htr]
  exact integral_beta_const _

end rec

end W46C

namespace W46C

section avgchan

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem rp_add (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (t : ℝ) (Q1 Q2 : Matrix J J ℂ) :
    WildeQIT.Recover.rotatedPetz τ N t (Q1 + Q2) =
      WildeQIT.Recover.rotatedPetz τ N t Q1 + WildeQIT.Recover.rotatedPetz τ N t Q2 := by
  unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    WildeQIT.Recover.adjointMap
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem rp_smul (τ : Matrix I I ℂ) (N : WildeQIT.QChannel I J) (t : ℝ) (c : ℂ)
    (Q : Matrix J J ℂ) :
    WildeQIT.Recover.rotatedPetz τ N t (c • Q) = c • WildeQIT.Recover.rotatedPetz τ N t Q := by
  unfold WildeQIT.Recover.rotatedPetz WildeQIT.Recover.rotU WildeQIT.Recover.petzMap
    WildeQIT.Recover.adjointMap
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The Choi matrix of a Kraus channel is positive semidefinite. -/
theorem cj_Q_psd (R : WildeQIT.QChannel J I) :
    (Matrix.of fun (r c : J × I) => R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2).PosSemidef := by
  have e : (Matrix.of fun (r c : J × I) => R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2) =
      ∑ m, (Matrix.of fun (r : J × I) (_ : Unit) => star (R.K m r.2 r.1)) *
        (Matrix.of fun (r : J × I) (_ : Unit) => star (R.K m r.2 r.1))ᴴ := by
    ext r c
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      WildeQIT.QChannel.apply, Finset.univ_unique, Finset.sum_singleton, star_star]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_eq_single r.1]
    · rw [Finset.sum_eq_single c.1]
      · simp [Matrix.single_apply, mul_comm]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero]
      · simp
      · intro a _
        simp [Matrix.single_apply, Ne.symm hb]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun m _ => Matrix.posSemidef_self_mul_conjTranspose _)

end avgchan

end W46C

namespace W46C

section avg2

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem ext_of_trace_mul {k : Type} [Fintype k] [DecidableEq k] (A B : Matrix k k ℂ)
    (h : ∀ X : Matrix k k ℂ, (A * X).trace = (B * X).trace) : A = B := by
  ext a b
  have := h (Matrix.single b a 1)
  have e : ∀ K : Matrix k k ℂ, (K * Matrix.single b a 1).trace = K a b := by
    intro K
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [e, e] at this
  exact this

/-- The averaged completed map. -/
noncomputable def Ravg {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (a0 : I) (Q : Matrix J J ℂ) : Matrix I I ℂ :=
  recovery τ (QAlgorithms.krausApply E) Q +
    Matrix.trace ((1 - WildeQIT.Recover.supportProj ((toQ E hE).apply τ)) * Q) •
      Matrix.single a0 a0 (1 : ℂ)

theorem recovery_add {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (Q1 Q2 : Matrix J J ℂ) :
    recovery τ (QAlgorithms.krausApply E) (Q1 + Q2) =
      recovery τ (QAlgorithms.krausApply E) Q1 + recovery τ (QAlgorithms.krausApply E) Q2 := by
  ext i j
  rw [Matrix.add_apply, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ,
    ← integral_add (BC.int_beta (BC_rotatedPetz τ (toQ E hE) Q1) i j)
      (BC.int_beta (BC_rotatedPetz τ (toQ E hE) Q2) i j)]
  apply integral_congr_ae
  filter_upwards with t
  rw [rp_add, Matrix.add_apply, mul_add]

theorem recovery_smul {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (c : ℂ) (Q : Matrix J J ℂ) :
    recovery τ (QAlgorithms.krausApply E) (c • Q) =
      c • recovery τ (QAlgorithms.krausApply E) Q := by
  ext i j
  rw [Matrix.smul_apply, recovery_eq E hE τ hτ, recovery_eq E hE τ hτ, smul_eq_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [rp_smul, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def RavgL {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun Q := Ravg E hE τ a0 Q
  map_add' Q1 Q2 := by
    unfold Ravg
    rw [recovery_add E hE τ hτ, Matrix.mul_add, Matrix.trace_add, add_smul]
    abel
  map_smul' c Q := by
    unfold Ravg
    rw [recovery_smul E hE τ hτ, Matrix.mul_smul, Matrix.trace_smul, smul_add, smul_assoc,
      RingHom.id_apply]

theorem Ravg_trace {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) (Q : Matrix J J ℂ) :
    (Ravg E hE τ a0 Q).trace = Q.trace := by
  unfold Ravg
  rw [Matrix.trace_add, recovery_trace_gen E hE τ hτ, Matrix.trace_smul]
  have h1 : ∀ t : ℝ, (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) Q).trace =
      Q.trace - Matrix.trace ((1 - WildeQIT.Recover.supportProj ((toQ E hE).apply τ)) * Q) := by
    intro t
    have := completed_trace τ hτ (toQ E hE) (t / 2) a0 Q
    rw [Matrix.trace_add, Matrix.trace_smul] at this
    have hs : (Matrix.single a0 a0 (1 : ℂ)).trace = 1 := by
      simp [Matrix.trace, Matrix.single_apply]
    rw [hs, smul_eq_mul, mul_one] at this
    rw [← this]; ring
  simp_rw [h1]
  rw [integral_beta_const]
  have hs : (Matrix.single a0 a0 (1 : ℂ)).trace = 1 := by
    simp [Matrix.trace, Matrix.single_apply]
  rw [hs, smul_eq_mul, mul_one]
  ring

end avg2

end W46C

namespace W46C

section avg3

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem cj_Ravg_psd {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) :
    (OCB2012.cjMatrix (RavgL E hE τ hτ a0)).PosSemidef := by
  set P := WildeQIT.Recover.supportProj ((toQ E hE).apply τ) with hP
  set CJt : ℝ → Matrix (J × I) (J × I) ℂ := fun t => Matrix.of fun r c =>
      (WildeQIT.Recover.rotatedPetz τ (toQ E hE) (t / 2) (Matrix.single c.1 r.1 (1 : ℂ)) +
        Matrix.trace ((1 - P) * Matrix.single c.1 r.1 (1 : ℂ)) •
          Matrix.single a0 a0 (1 : ℂ)) c.2 r.2 with hCJt
  have hpsd : ∀ t, 0 ≤ CJt t := by
    intro t
    obtain ⟨R, h1, -⟩ := completion τ hτ (toQ E hE) (t / 2) a0
    have e : CJt t = Matrix.of fun (r c : J × I) =>
        R.apply (Matrix.single c.1 r.1 (1 : ℂ)) c.2 r.2 := by
      ext r c; simp only [hCJt, Matrix.of_apply, h1, hP]
    rw [e, Matrix.nonneg_iff_posSemidef]; exact cj_Q_psd R
  have hent : ∀ r c, Integrable (fun t => CJt t r c) μβ := by
    intro r c
    have hb := BC.int_μβ (BC_rotatedPetz τ (toQ E hE) (Matrix.single c.1 r.1 (1 : ℂ))) c.2 r.2
    have hc := integrable_const (μ := μβ) (Matrix.trace ((1 - P) * Matrix.single c.1 r.1 (1 : ℂ)) *
      Matrix.single a0 a0 (1 : ℂ) c.2 r.2)
    have := hb.add hc
    simp only [hCJt, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact this
  have hint : Integrable CJt μβ := int_of_entries μβ CJt hent
  have hconv : Convex ℝ (Set.Ici (0 : Matrix (J × I) (J × I) ℂ)) :=
    (CFC.concaveOn_sqrt (A := Matrix (J × I) (J × I) ℂ)).1
  have hmem := hconv.integral_mem ici_closed (Filter.Eventually.of_forall hpsd) hint
  have heq : ∫ t, CJt t ∂μβ = OCB2012.cjMatrix (RavgL E hE τ hτ a0) := by
    ext r c
    rw [integral_entry μβ CJt hint r c, integral_μβ]
    simp only [OCB2012.cjMatrix, RavgL, LinearMap.coe_mk, AddHom.coe_mk, Ravg, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, hCJt, smul_eq_mul]
    rw [recovery_eq E hE τ hτ]
    simp_rw [mul_add]
    have h2 : Integrable (fun t : ℝ => (betaZero t : ℂ) *
        (((1 - P) * Matrix.single c.1 r.1 (1 : ℂ)).trace * Matrix.single a0 a0 (1 : ℂ) c.2 r.2)) :=
      (betaZero_int.ofReal).mul_const _
    rw [integral_add (BC.int_beta (BC_rotatedPetz τ (toQ E hE) (Matrix.single c.1 r.1 (1 : ℂ)))
      c.2 r.2) h2, integral_beta_const]
  rw [← heq, ← Matrix.nonneg_iff_posSemidef]
  exact hmem

theorem Ravg_channel {m : ℕ} (E : Fin m → Matrix J I ℂ) (hE : QAlgorithms.IsKrausFamily E)
    (τ : Matrix I I ℂ) (hτ : τ.PosSemidef) (a0 : I) :
    QAlgorithms.IsChannel (Ravg E hE τ a0) := by
  obtain ⟨K, hK⟩ := OCB2012.exists_kraus_of_cj_posSemidef (RavgL E hE τ hτ a0)
    (cj_Ravg_psd E hE τ hτ a0)
  have hK' : ∀ ρ, Ravg E hE τ a0 ρ = PeresTerno.krausUpdate K ρ := fun ρ => hK ρ
  have hKF : ∑ x, (K x)ᴴ * K x = 1 := by
    apply ext_of_trace_mul
    intro X
    rw [Matrix.one_mul, ← Ravg_trace E hE τ hτ a0 X, hK' X]
    unfold PeresTerno.krausUpdate
    rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.trace_mul_comm (K x * X), ← Matrix.mul_assoc]
  refine ⟨Fintype.card (J × I), fun j => K ((Fintype.equivFin (J × I)).symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [← hKF]
    exact Equiv.sum_comp (Fintype.equivFin (J × I)).symm (fun x => (K x)ᴴ * K x)
  · intro ρ
    rw [hK' ρ]
    unfold PeresTerno.krausUpdate QAlgorithms.krausApply
    exact (Equiv.sum_comp (Fintype.equivFin (J × I)).symm (fun x => K x * ρ * (K x)ᴴ)).symm

end avg3

end W46C

namespace W46C

/-! ### Relative entropy bridge, `gTr` bounds, root fidelity -/

section ent

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spectralFun_smul (c : ℂ) (f : ℝ → ℂ) (X : Matrix n n ℂ) :
    WildeQIT.Recover.spectralFun (fun x => c * f x) X = c • WildeQIT.Recover.spectralFun f X := by
  unfold WildeQIT.Recover.spectralFun
  split_ifs with h
  · rw [show Matrix.diagonal (fun i => c * f (h.eigenvalues i)) =
        c • Matrix.diagonal (fun i => f (h.eigenvalues i)) by
        ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · simp

theorem log2_ne : (Real.log 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.log_pos one_lt_two).ne'

theorem cfc_log_eq (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc Real.log X = (Real.log 2 : ℂ) • WildeQIT.Recover.log2Op X := by
  rw [cfc_eq_spectralFun _ X hX]
  unfold WildeQIT.Recover.log2Op
  rw [← spectralFun_smul]
  congr 1
  funext x
  split_ifs with h
  · simp [h]
  · rw [Real.logb]
    push_cast
    field_simp [log2_ne]

theorem cfc_xlogx_eq (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) X = X * ((Real.log 2 : ℂ) • WildeQIT.Recover.log2Op X) := by
  have h1 : cfc (fun x : ℝ => x * Real.log x) X =
      WildeQIT.Recover.spectralFun (fun x => (x : ℂ) * (Real.log x : ℂ)) X := by
    rw [cfc_eq_spectralFun _ X hX]
    congr 1
    funext x
    push_cast
    rfl
  rw [h1, ← spectralFun_mul (fun x : ℝ => (x : ℂ)) (fun x => (Real.log x : ℂ)) X hX,
    spectralFun_id X hX, ← cfc_eq_spectralFun Real.log X hX, cfc_log_eq X hX]

theorem relEnt_eq (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    relativeEntropy ρ σ = ((Real.log 2 : ℝ) : EReal) * WildeQIT.Recover.qRelEntropy ρ σ := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
    WildeQIT.Recover.qRelEntropy
  by_cases h : IsSupported ρ σ
  · have h' : WildeQIT.Recover.SuppSubset ρ σ := h
    rw [if_pos h, if_pos h', ← EReal.coe_mul]
    congr 1
    rw [cfc_xlogx_eq ρ hρ, cfc_log_eq σ hσ, Matrix.mul_smul, Matrix.mul_smul, ← smul_sub,
      ← Matrix.mul_sub, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · have h' : ¬ WildeQIT.Recover.SuppSubset ρ σ := h
    rw [if_neg h, if_neg h']
    exact (EReal.coe_mul_top_of_pos (Real.log_pos one_lt_two)).symm

theorem gTr_nonneg (Y : Matrix n n ℂ) : 0 ≤ gTr Y := by
  unfold gTr
  have h : 0 ≤ CFC.sqrt Y := CFC.sqrt_nonneg Y
  rw [Matrix.nonneg_iff_posSemidef] at h
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem gTr_le (Y : Matrix n n ℂ) (hY : 0 ≤ Y) :
    2 * gTr Y ≤ Fintype.card n + Y.trace.re := by
  have hs : IsSelfAdjoint (CFC.sqrt Y) := (CFC.sqrt_nonneg Y).isSelfAdjoint
  have hss : CFC.sqrt Y * CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY
  have hpsd : ((1 - CFC.sqrt Y)ᴴ * (1 - CFC.sqrt Y)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have hsh : (CFC.sqrt Y)ᴴ = CFC.sqrt Y := by
    rw [← Matrix.star_eq_conjTranspose]; exact hs.star_eq
  have e : (1 - CFC.sqrt Y)ᴴ * (1 - CFC.sqrt Y) = 1 - (2 : ℂ) • CFC.sqrt Y + Y := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hsh, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hss, two_smul]
    abel
  rw [e] at hpsd
  have h2 := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Complex.add_re,
    Complex.sub_re, smul_eq_mul] at h2
  have e2 : (2 * (CFC.sqrt Y).trace).re = 2 * (CFC.sqrt Y).trace.re := by simp [Complex.mul_re]
  rw [e2, Complex.natCast_re] at h2
  unfold gTr
  linarith

theorem rootF_eq_gTr (ω σ : Matrix n n ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.rootFidelity ω σ = gTr (CFC.sqrt ω * σ * CFC.sqrt ω) := by
  unfold WildeQIT.rootFidelity WildeQIT.traceNorm gTr
  have hω0 : 0 ≤ ω := Matrix.nonneg_iff_posSemidef.mpr hω.1
  have hsω : (CFC.sqrt ω)ᴴ = CFC.sqrt ω := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg ω).isSelfAdjoint.star_eq
  have hsσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg σ).isSelfAdjoint.star_eq
  have h1 : (CFC.sqrt ω * CFC.sqrt σ)ᴴ * (CFC.sqrt ω * CFC.sqrt σ) =
      CFC.sqrt σ * ω * CFC.sqrt σ := by
    rw [Matrix.conjTranspose_mul, hsω, hsσ, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ω),
      CFC.sqrt_mul_sqrt_self ω hω0, ← Matrix.mul_assoc]
  rw [h1]
  exact (FuchsThesis.Fidelity.eq_3_82 ω σ hω hσ).2.1

end ent

end W46C

namespace W46C

/-! ### Concavity of the root fidelity under the `β₀` average -/

section avgfid

variable {n : Type} [Fintype n] [DecidableEq n]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem BC.cont {F : ℝ → Matrix n n ℂ} (hF : BC F) : Continuous F :=
  continuous_pi (fun i => continuous_pi (fun j => hF.1 i j))

theorem avg_fid (ω : Matrix n n ℂ) (hω : WildeQIT.IsDensityOperator ω) (σf : ℝ → Matrix n n ℂ)
    (hBC : BC σf) (hσd : ∀ t, WildeQIT.IsDensityOperator (σf t)) (avg : Matrix n n ℂ)
    (havg : ∀ i j, avg i j = ∫ t, (betaZero t : ℂ) * σf t i j)
    (havgd : WildeQIT.IsDensityOperator avg) :
    ∫ t, betaZero t * WildeQIT.rootFidelity ω (σf t) ≤ WildeQIT.rootFidelity ω avg := by
  set S := CFC.sqrt ω with hS
  have hSh : Sᴴ = S := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg ω).isSelfAdjoint.star_eq
  set f : ℝ → Matrix n n ℂ := fun t => S * σf t * S with hf
  have hfBC : BC f := ((BC.const S).mul hBC).mul (BC.const S)
  have hf0 : ∀ t, 0 ≤ f t := by
    intro t
    rw [Matrix.nonneg_iff_posSemidef]
    have := (hσd t).1.mul_mul_conjTranspose_same S
    rw [hSh] at this
    exact this
  have hfi : Integrable f μβ := int_of_entries μβ f (fun i j => BC.int_μβ hfBC i j)
  obtain ⟨-, K, hK⟩ := hfBC
  have hgc : Continuous (fun t => gTr (f t)) :=
    gTr_cont.comp_continuous (BC.cont (((BC.const S).mul hBC).mul (BC.const S))) hf0
  have hgb : ∀ t, ‖gTr (f t)‖ ≤ (Fintype.card n + Fintype.card n * K) / 2 := by
    intro t
    have h1 := gTr_le (f t) (hf0 t)
    have h2 := gTr_nonneg (f t)
    have h3 : (f t).trace.re ≤ Fintype.card n * K := by
      calc (f t).trace.re ≤ ‖(f t).trace‖ := Complex.re_le_norm _
        _ ≤ ∑ i, ‖f t i i‖ := by rw [Matrix.trace]; exact norm_sum_le _ _
        _ ≤ ∑ _i : n, K := Finset.sum_le_sum (fun i _ => hK t i i)
        _ = Fintype.card n * K := by simp [Finset.sum_const, Finset.card_univ]
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    linarith
  have hgi : Integrable (fun t => gTr (f t)) μβ :=
    Integrable.of_bound hgc.aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)
  have hJ := jensen_gTr μβ f hf0 hfi hgi
  have hL : ∫ t, gTr (f t) ∂μβ = ∫ t, betaZero t * WildeQIT.rootFidelity ω (σf t) := by
    rw [integral_μβ_real]
    apply integral_congr_ae
    filter_upwards with t
    rw [rootF_eq_gTr ω (σf t) hω (hσd t)]
  have hR : ∫ t, f t ∂μβ = S * avg * S := by
    ext i j
    rw [integral_entry μβ f hfi i j]
    have hSσ : BC (fun t => S * σf t) := (BC.const S).mul hBC
    have e1 : ∀ t, f t i j = ∑ l, (S * σf t) i l * S l j := fun t => by
      simp only [hf]; rw [Matrix.mul_apply]
    simp_rw [e1]
    rw [integral_finset_sum _ (fun l _ => (BC.int_μβ hSσ i l).mul_const _), Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_mul_const]
    congr 1
    have e2 : ∀ t, (S * σf t) i l = ∑ k, S i k * σf t k l := fun t => Matrix.mul_apply
    simp_rw [e2]
    rw [integral_finset_sum _ (fun k _ => (BC.int_μβ hBC k l).const_mul _), Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_μβ, ← havg]
  rw [← hL, rootF_eq_gTr ω avg hω havgd, ← hR]
  exact hJ

end avgfid

end W46C

namespace W46C

/-! ### Tangent-line bound for the integrated `-log₂ F` -/

section tangent

open scoped ENNReal

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem ofReal_integral_le (g : ℝ → ℝ) (hg : Integrable g) :
    ENNReal.ofReal (∫ t, g t) ≤ ∫⁻ t, ENNReal.ofReal (g t) := by
  have hp : Integrable (fun t => max (g t) 0) := hg.pos_part
  have h1 : ∫ t, g t ≤ ∫ t, max (g t) 0 :=
    integral_mono hg hp (fun t => le_max_left _ _)
  have h2 : ENNReal.ofReal (∫ t, max (g t) 0) = ∫⁻ t, ENNReal.ofReal (max (g t) 0) :=
    ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall (fun t => le_max_right _ _))
  have h3 : (fun t => ENNReal.ofReal (max (g t) 0)) = fun t => ENNReal.ofReal (g t) := by
    funext t
    rcases le_total (g t) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  calc ENNReal.ofReal (∫ t, g t) ≤ ENNReal.ofReal (∫ t, max (g t) 0) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ t, ENNReal.ofReal (g t) := by rw [h2, h3]

theorem betaZero_pos (t : ℝ) : 0 < betaZero t := by
  unfold betaZero
  have := Real.cosh_pos (Real.pi * t)
  have := Real.pi_pos
  positivity

theorem tangent_bound (F : ℝ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hFi : Integrable (fun t => betaZero t * F t)) (c : ℝ) (hc : 0 < c) :
    ENNReal.ofReal ((2 / Real.log 2) * (-Real.log c - ((∫ t, betaZero t * F t) - c) / c)) ≤
      ∫⁻ t, ENNReal.ofReal (betaZero t) * WildeQIT.Recover.negLog2 (F t ^ 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set h : ℝ → ℝ := fun t =>
    (2 / Real.log 2) * ((-Real.log c + 1) * betaZero t - (betaZero t * F t) / c) with hh
  have hhi : Integrable h := by
    have h1 : Integrable (fun t => (-Real.log c + 1) * betaZero t) := betaZero_int.const_mul _
    have h2 : Integrable (fun t => (betaZero t * F t) / c) := hFi.div_const _
    exact (h1.sub h2).const_mul _
  have hint : ∫ t, h t = (2 / Real.log 2) * (-Real.log c - ((∫ t, betaZero t * F t) - c) / c) := by
    simp only [hh]
    rw [integral_const_mul, integral_sub (betaZero_int.const_mul _) (hFi.div_const _),
      integral_const_mul, integral_div, betaZero_one]
    field_simp
    ring
  rw [← hint]
  refine le_trans (ofReal_integral_le h hhi) (lintegral_mono (fun t => ?_))
  have hb := betaZero_pos t
  by_cases hFt : F t = 0
  · have : WildeQIT.Recover.negLog2 (F t ^ 2) = ⊤ := by
      unfold WildeQIT.Recover.negLog2; rw [if_pos (by rw [hFt]; norm_num)]
    rw [this, ENNReal.mul_top (by simpa using hb)]
    exact le_top
  · have hpos : 0 < F t := lt_of_le_of_ne (hF0 t) (Ne.symm hFt)
    have hsq : ¬ F t ^ 2 ≤ 0 := not_le.mpr (by positivity)
    unfold WildeQIT.Recover.negLog2
    rw [if_neg hsq, ← ENNReal.ofReal_mul hb.le]
    apply ENNReal.ofReal_le_ofReal
    simp only [hh]
    have hlog : Real.log (F t / c) ≤ F t / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hFt hc.ne'] at hlog
    have hlb : Real.logb 2 (F t ^ 2) = 2 * Real.log (F t) / Real.log 2 := by
      rw [Real.logb, Real.log_pow]; push_cast; ring
    rw [hlb]
    have key : (-Real.log c + 1) - F t / c ≤ -Real.log (F t) := by
      have : F t / c - 1 = F t / c - 1 := rfl
      linarith
    have e : (2 / Real.log 2) * ((-Real.log c + 1) * betaZero t - (betaZero t * F t) / c) =
        betaZero t * ((2 / Real.log 2) * ((-Real.log c + 1) - F t / c)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [show -(2 * Real.log (F t) / Real.log 2) = (2 / Real.log 2) * (-Real.log (F t)) by ring]
    exact mul_le_mul_of_nonneg_left key (by positivity)

end tangent

end W46C

namespace W46C

section final

variable {n : Type} [Fintype n] [DecidableEq n]

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)

theorem rootF_int (ω : Matrix n n ℂ) (hω : WildeQIT.IsDensityOperator ω) (σf : ℝ → Matrix n n ℂ)
    (hBC : BC σf) (hσd : ∀ t, WildeQIT.IsDensityOperator (σf t)) :
    Integrable (fun t => betaZero t * WildeQIT.rootFidelity ω (σf t)) ∧
      ∀ t, 0 ≤ WildeQIT.rootFidelity ω (σf t) := by
  set S := CFC.sqrt ω with hS
  have hSh : Sᴴ = S := by
    rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg ω).isSelfAdjoint.star_eq
  set f : ℝ → Matrix n n ℂ := fun t => S * σf t * S with hf
  have hfBC : BC f := ((BC.const S).mul hBC).mul (BC.const S)
  have hf0 : ∀ t, 0 ≤ f t := by
    intro t
    rw [Matrix.nonneg_iff_posSemidef]
    have := (hσd t).1.mul_mul_conjTranspose_same S
    rw [hSh] at this
    exact this
  have heq : ∀ t, WildeQIT.rootFidelity ω (σf t) = gTr (f t) :=
    fun t => rootF_eq_gTr ω (σf t) hω (hσd t)
  obtain ⟨-, K, hK⟩ := hfBC
  have hgc : Continuous (fun t => gTr (f t)) :=
    gTr_cont.comp_continuous (BC.cont (((BC.const S).mul hBC).mul (BC.const S))) hf0
  have hgb : ∀ t, ‖gTr (f t)‖ ≤ (Fintype.card n + Fintype.card n * K) / 2 := by
    intro t
    have h1 := gTr_le (f t) (hf0 t)
    have h2 := gTr_nonneg (f t)
    have h3 : (f t).trace.re ≤ Fintype.card n * K := by
      calc (f t).trace.re ≤ ‖(f t).trace‖ := Complex.re_le_norm _
        _ ≤ ∑ i, ‖f t i i‖ := by rw [Matrix.trace]; exact norm_sum_le _ _
        _ ≤ ∑ _i : n, K := Finset.sum_le_sum (fun i _ => hK t i i)
        _ = Fintype.card n * K := by simp [Finset.sum_const, Finset.card_univ]
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    linarith
  refine ⟨?_, fun t => by rw [heq]; exact gTr_nonneg _⟩
  simp_rw [heq]
  exact betaZero_int.mul_bdd hgc.aestronglyMeasurable (Filter.Eventually.of_forall hgb)

end final

end W46C

open QAlgorithms.Papers.Independent.Dependency50.P21 (betaZero)
open scoped ENNReal

theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ω τ : Matrix I I ℂ) (hω : WildeQIT.IsDensityOperator ω) (hτ : WildeQIT.IsDensityOperator τ)
    (hsupp : IsSupported ω τ) (Nch : QAlgorithms.Superop I J) (hN : QAlgorithms.IsChannel Nch) :
    (∀ u : ℝ, ∀ X : Matrix J J ℂ, WildeQIT.Recover.supportProj (Nch τ) * X * WildeQIT.Recover.supportProj (Nch τ) = X →
      (rotatedPetz τ Nch (u / 2) X).trace = X.trace) ∧
    (∀ X : Matrix J J ℂ, WildeQIT.Recover.supportProj (Nch τ) * X * WildeQIT.Recover.supportProj (Nch τ) = X →
      (recovery τ Nch X).trace = X.trace) ∧
    (∀ u : ℝ, ∃ R : QAlgorithms.Superop J I, QAlgorithms.IsChannel R ∧
      ∀ X : Matrix J J ℂ, WildeQIT.Recover.supportProj (Nch τ) * X * WildeQIT.Recover.supportProj (Nch τ) = X →
        R X = rotatedPetz τ Nch (u / 2) X) ∧
    (∃ R : QAlgorithms.Superop J I, QAlgorithms.IsChannel R ∧
      ∀ X : Matrix J J ℂ, WildeQIT.Recover.supportProj (Nch τ) * X * WildeQIT.Recover.supportProj (Nch τ) = X →
        R X = recovery τ Nch X) ∧
    fidelityPenalty (WildeQIT.rootFidelity ω (recovery τ Nch (Nch ω))) ≤
      relativeEntropy ω τ - relativeEntropy (Nch ω) (Nch τ) := by
  obtain ⟨m, E, hE, hNE⟩ := hN
  have hNeq : Nch = QAlgorithms.krausApply E := funext hNE
  subst hNeq
  have hτp : τ.PosSemidef := hτ.1
  have hI : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hω.2
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨a0⟩ := hI
  set N := W46C.toQ E hE with hNdef
  have hNτh : (N.apply τ).IsHermitian := (W46C.kraus_psd E τ hτp).1
  have hPidem := W46C.supportProj_idem (N.apply τ) hNτh
  have hsuppX : ∀ X : Matrix J J ℂ,
      WildeQIT.Recover.supportProj (QAlgorithms.krausApply E τ) * X *
        WildeQIT.Recover.supportProj (QAlgorithms.krausApply E τ) = X →
      WildeQIT.Recover.supportProj (N.apply τ) * X = X :=
    fun X hX => W46C.supp_of_PXP _ X hPidem hX
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u X hX
    rw [W46C.rotatedPetz_eq E hE τ hτp]
    exact W46C.rotatedPetz_trace τ hτp N (u / 2) a0 X (hsuppX X hX)
  · intro X hX
    exact W46C.recovery_trace E hE τ hτp a0 X (hsuppX X hX)
  · intro u
    obtain ⟨R, -, h2⟩ := W46C.completion τ hτp N (u / 2) a0
    refine ⟨R.apply, W46C.isChannel_of_Q R, fun X hX => ?_⟩
    rw [h2 X (hsuppX X hX), W46C.rotatedPetz_eq E hE τ hτp]
  · refine ⟨W46C.Ravg E hE τ a0, W46C.Ravg_channel E hE τ hτp a0, fun X hX => ?_⟩
    unfold W46C.Ravg
    have h0 : Matrix.trace ((1 - WildeQIT.Recover.supportProj ((W46C.toQ E hE).apply τ)) * X) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hsuppX X hX, sub_self, Matrix.trace_zero]
    rw [h0, zero_smul, add_zero]
  · have hsupp' : WildeQIT.Recover.SuppSubset ω τ := hsupp
    have H := WildeQIT.Recover.theorem_12_5_1 ω τ N hω hτp hsupp'
    set L := ∫⁻ t : ℝ, ENNReal.ofReal (betaZero t) * WildeQIT.Recover.negLog2
      (WildeQIT.fidelity ω (WildeQIT.Recover.rotatedPetz τ N (t / 2) (N.apply ω))) with hLdef
    set a := (ω * (WildeQIT.Recover.log2Op ω - WildeQIT.Recover.log2Op τ)).trace.re with ha
    have hqa : WildeQIT.Recover.qRelEntropy ω τ = (a : EReal) := by
      unfold WildeQIT.Recover.qRelEntropy; rw [if_pos hsupp']
    have hNsupp : WildeQIT.Recover.SuppSubset (N.apply ω) (N.apply τ) := by
      by_contra hns
      have h1 : WildeQIT.Recover.qRelEntropy (N.apply ω) (N.apply τ) = ⊤ := by
        unfold WildeQIT.Recover.qRelEntropy; rw [if_neg hns]
      rw [hqa, h1, EReal.sub_top] at H
      exact EReal.coe_ennreal_ne_bot L (le_bot_iff.mp H)
    set b := ((N.apply ω) * (WildeQIT.Recover.log2Op (N.apply ω) -
      WildeQIT.Recover.log2Op (N.apply τ))).trace.re with hb
    have hqb : WildeQIT.Recover.qRelEntropy (N.apply ω) (N.apply τ) = (b : EReal) := by
      unfold WildeQIT.Recover.qRelEntropy; rw [if_pos hNsupp]
    rw [hqa, hqb, ← EReal.coe_sub] at H
    have hLtop : L ≠ ⊤ := by
      intro h
      rw [h, EReal.coe_ennreal_top] at H
      exact absurd H (not_le.mpr (EReal.coe_lt_top _))
    have hLr : (L : EReal) = ((L.toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hLtop]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hLle : L.toReal ≤ a - b := by
      rw [hLr] at H; exact EReal.coe_le_coe_iff.mp H
    have hR1 : relativeEntropy ω τ = ((Real.log 2 * a : ℝ) : EReal) := by
      rw [W46C.relEnt_eq ω τ hω.1.1 hτp.1, hqa, ← EReal.coe_mul]
    have hR2 : relativeEntropy (QAlgorithms.krausApply E ω) (QAlgorithms.krausApply E τ) =
        ((Real.log 2 * b : ℝ) : EReal) := by
      rw [W46C.relEnt_eq _ _ (W46C.kraus_psd E ω hω.1).1 (W46C.kraus_psd E τ hτp).1]
      rw [show QAlgorithms.krausApply E ω = N.apply ω from rfl,
        show QAlgorithms.krausApply E τ = N.apply τ from rfl, hqb, ← EReal.coe_mul]
    rw [hR1, hR2, ← EReal.coe_sub]
    have hPNω : WildeQIT.Recover.supportProj (N.apply τ) * N.apply ω = N.apply ω :=
      W46C.supportProj_mul_of_supp _ _ (W46C.kraus_psd E ω hω.1).1 hNτh hNsupp
    have hNωd : WildeQIT.IsDensityOperator (N.apply ω) :=
      ⟨W46C.Q_psd N ω hω.1, by rw [W46C.Q_trace]; exact hω.2⟩
    set σf : ℝ → Matrix I I ℂ := fun t => WildeQIT.Recover.rotatedPetz τ N (t / 2) (N.apply ω)
      with hσf
    have hσd : ∀ t, WildeQIT.IsDensityOperator (σf t) := fun t =>
      ⟨W46C.rotatedPetz_psd τ hτp N (t / 2) a0 _ hPNω hNωd.1, by
        show (WildeQIT.Recover.rotatedPetz τ N (t / 2) (N.apply ω)).trace = 1
        rw [W46C.rotatedPetz_trace τ hτp N (t / 2) a0 _ hPNω]; exact hNωd.2⟩
    have hBC : W46C.BC σf := W46C.BC_rotatedPetz τ N (N.apply ω)
    set avg := recovery τ (QAlgorithms.krausApply E) (QAlgorithms.krausApply E ω) with havgdef
    have havg : ∀ i j, avg i j = ∫ t, (betaZero t : ℂ) * σf t i j :=
      fun i j => W46C.recovery_eq E hE τ hτp _ i j
    have havgR : avg = W46C.Ravg E hE τ a0 (N.apply ω) := by
      unfold W46C.Ravg
      have h0 : Matrix.trace ((1 - WildeQIT.Recover.supportProj ((W46C.toQ E hE).apply τ)) *
          N.apply ω) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hPNω, sub_self, Matrix.trace_zero]
      rw [h0, zero_smul, add_zero]
      rfl
    have havgd : WildeQIT.IsDensityOperator avg := by
      obtain ⟨m', K, -, hKR⟩ := W46C.Ravg_channel E hE τ hτp a0
      refine ⟨?_, ?_⟩
      · rw [havgR, hKR]; exact W46C.kraus_psd K _ hNωd.1
      · rw [havgR, W46C.Ravg_trace E hE τ hτp a0]; exact hNωd.2
    have hJ := W46C.avg_fid ω hω σf hBC hσd avg havg havgd
    obtain ⟨hFi, hF0⟩ := W46C.rootF_int ω hω σf hBC hσd
    set Φ := ∫ t, betaZero t * WildeQIT.rootFidelity ω (σf t) with hΦ
    set R := WildeQIT.rootFidelity ω avg with hRdef
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have htan : ∀ c : ℝ, 0 < c → (2 / Real.log 2) * (-Real.log c - (Φ - c) / c) ≤ L.toReal := by
      intro c hc
      have h1 := W46C.tangent_bound (fun t => WildeQIT.rootFidelity ω (σf t)) hF0 hFi c hc
      have h2 : (∫⁻ t, ENNReal.ofReal (betaZero t) *
          WildeQIT.Recover.negLog2 (WildeQIT.rootFidelity ω (σf t) ^ 2)) = L := by
        rw [hLdef]; rfl
      rw [h2] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hLtop).mp h1
    unfold fidelityPenalty QAlgorithms.Papers.Independent.Dependency50.P21.extendedLog
    by_cases hR : R ≤ 0
    · exfalso
      have hΦ0 : Φ ≤ 0 := le_trans hJ hR
      set x := L.toReal with hx
      set c := Real.exp (-(Real.log 2 / 2) * x - 1) with hc
      have hcpos : 0 < c := Real.exp_pos _
      have h1 := htan c hcpos
      have hlogc : Real.log c = -(Real.log 2 / 2) * x - 1 := Real.log_exp _
      have hΦc : Φ / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΦ0 hcpos.le
      have e : (2 / Real.log 2) * (-Real.log c - (Φ - c) / c) =
          x + (2 / Real.log 2) * (2 - Φ / c) := by
        rw [hlogc]; field_simp; ring
      rw [e] at h1
      have : 0 < (2 / Real.log 2) * (2 - Φ / c) := by
        apply mul_pos (by positivity); linarith
      linarith
    · rw [if_neg hR]
      have hRpos : 0 < R := lt_of_not_ge hR
      have h1 := htan R hRpos
      have h2 : (Φ - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRpos.le
      have h3 : (2 / Real.log 2) * (-Real.log R) ≤ L.toReal := by
        have : (2 / Real.log 2) * (-Real.log R) ≤
            (2 / Real.log 2) * (-Real.log R - (Φ - R) / R) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        linarith
      have key : -(2 * Real.log R) ≤ Real.log 2 * a - Real.log 2 * b := by
        have h4 : (2 / Real.log 2) * (-Real.log R) ≤ a - b := le_trans h3 hLle
        have h5 : -(2 * Real.log R) = Real.log 2 * ((2 / Real.log 2) * (-Real.log R)) := by
          field_simp
        rw [h5]
        have := mul_le_mul_of_nonneg_left h4 hl2.le
        linarith
      have e : -(2 * ((Real.log R : ℝ) : EReal)) = ((-(2 * Real.log R) : ℝ) : EReal) := by
        rw [EReal.coe_neg, EReal.coe_mul]; rfl
      rw [e]
      exact EReal.coe_le_coe_iff.mpr key
