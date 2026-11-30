-- Prove2me | solution 1 for GlobalTheory.TorusLip.norm_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:34.891156+00:00
-- url     : https://prove2.me/submissions/04985c9d-cbe4-4554-a7f8-4c4bd8358747

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound
import Theorems.hex_70.hex_86.Thm_GlobalTheory_TorusLip_decay_shift
import Theorems.hex_12.hex_72.Thm_GlobalTheory_TorusLip_inner_move
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_TorusLip_integral_conj
import Theorems.hex_7f.hex_0d.Thm_GlobalTheory_TorusLip_isURep_umat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c6.hex_a2.Thm_GlobalTheory_Count_Cartan_cartan_distances
import Theorems.hex_73.hex_df.Thm_GlobalTheory_T_unitary_rep_matrix_coefficient_bound
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.TorusLip
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.TorusLip
theorem _root_.solution (hn : 1 ≤ n) {W : Submodule ℂ (Fin n → ℂ)} {ν : Measure (UJ ε)} (hW : IsIsoC ε W)
    (hν : IsHaarSub (NW ε W) ν) {β : UJ ε → ENNReal} (hβ : Measurable β) (hβt : ∀ y, β y ≠ ⊤)
    (hβ1 : ∀ y, ∫⁻ m, β (m⁻¹ * y) ∂ν = 1) {x : UJ ε} {r : ℝ}
    (h1 : ν.map (fun m => x * m * x⁻¹) = ENNReal.ofReal (Real.exp r) • ν)
    (h2 : ν.map (fun m => x⁻¹ * m * x⁻¹⁻¹) = ENNReal.ofReal (Real.exp (-r)) • ν)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d c : ℝ} (hσ : IsURepOn (UJset ε) σ)
    (hd : IsFdeg (muG ε) σ d) (hc : 8 * n * rkR ε < c) {v u : H}
    (hu : ∃ C : ℝ, ∀ g : UJ ε, ‖⟪v, σ (umat g) u⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g))))
    (hv : ∃ C : ℝ, ∀ g : UJ ε, ‖⟪v, σ (umat g) v⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g)))) :
    Integrable (fun g : UJ ε => (β g).toReal * ‖∫ m, ⟪v, σ (umat (m * (x * g))) u⟫_ℂ ∂ν‖ ^ 2) (muG ε) ∧
      ∫ g : UJ ε, (β g).toReal * ‖∫ m, ⟪v, σ (umat (m * (x * g))) u⟫_ℂ ∂ν‖ ^ 2 ∂(muG ε) =
        Real.exp (-r) * ((∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re * (‖u‖ ^ 2 / d)) := by
  have hρ : IsURep (fun g : UJ ε => σ (umat g)) := isURep_umat hσ
  have im : ∀ (a g' : UJ ε) (p q : H), ⟪σ (umat a⁻¹) p, σ (umat g') q⟫_ℂ = ⟪p, σ (umat (a * g')) q⟫_ℂ :=
    fun a g' p q => inner_move hρ a g' p q
  have hmul : ∀ a b : UJ ε, σ (umat (a * b)) = (σ (umat a)).comp (σ (umat b)) := fun a b => hρ.2.1 a b
  have cd := GlobalTheory.Count.Cartan.cartan_distances n ε
  have hinv : ∀ g : UJ ε, dOp (umat g⁻¹) = dOp (umat g) := fun g => (cd.2.1 g g hn).2.1
  have hsub : ∀ g g' : UJ ε, dOp (umat (g * g')) ≤ dOp (umat g) + dOp (umat g') :=
    fun g g' => (cd.2.1 g g' hn).2.2.1
  have hc0 : 0 ≤ c := le_trans (by positivity) hc.le
  set v₁ := σ (umat x⁻¹) v with hv₁
  have hA : ∀ g, ∫ m, ⟪v, σ (umat (m * (x * g))) u⟫_ℂ ∂ν =
      (Real.exp (-r) : ℂ) * ∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν := by
    intro g
    have key := integral_conj (Real.exp_pos r).le h1 (fun m => ⟪v, σ (umat (m * (x * g))) u⟫_ℂ)
    have e : ∀ m, ⟪v, σ (umat (x * m * x⁻¹ * (x * g))) u⟫_ℂ = ⟪v₁, σ (umat (m * g)) u⟫_ℂ := by
      intro m
      have : x * m * x⁻¹ * (x * g) = x * (m * g) := by group
      rw [this, hv₁, im]
    simp only [e] at key
    rw [key, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  obtain ⟨Cu, hCu⟩ := hu
  obtain ⟨Cv, hCv⟩ := hv
  have hd1 : ∃ C : ℝ, ∀ g : UJ ε, ‖⟪v₁, σ (umat g) u⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g))) := by
    refine ⟨Cu * Real.exp (c * (dOp (umat x) + dOp (umat (1 : UJ ε)))), fun g => ?_⟩
    have := decay_shift (δ := fun g : UJ ε => dOp (umat g)) hinv hsub hc0
      (f := fun g : UJ ε => ⟪v, σ (umat g) u⟫_ℂ) hCu x 1 g
    rw [hv₁, im]
    simpa only [mul_one] using this
  have hd2 : ∃ C : ℝ, ∀ g : UJ ε, ‖⟪v₁, σ (umat g) v₁⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g))) := by
    refine ⟨Cv * Real.exp (c * (dOp (umat x) + dOp (umat x⁻¹))), fun g => ?_⟩
    have := decay_shift (δ := fun g : UJ ε => dOp (umat g)) hinv hsub hc0
      (f := fun g : UJ ε => ⟪v, σ (umat g) v⟫_ℂ) hCv x x⁻¹ g
    have e : ⟪v₁, σ (umat g) v₁⟫_ℂ = ⟪v, σ (umat (x * g * x⁻¹)) v⟫_ℂ := by
      rw [hv₁, im, hmul (x * g) x⁻¹]; rfl
    rw [e]; exact this
  obtain ⟨-, hI2, hI3⟩ := GlobalTheory.T.unitary_rep_matrix_coefficient_bound n ε W ν hW hν β hβ hβt hβ1 H σ d c u v₁ v₁ hσ hd hc hd1 hd1 hd2
  have hpt : ∀ g, ((β g).toReal : ℂ) * ((∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν) *
      star (∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν)) =
      (((β g).toReal * ‖∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [hpt] at hI2 hI3
  have hR : Integrable (fun g => (β g).toReal * ‖∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν‖ ^ 2) (muG ε) := by
    exact hI2.re.congr (Filter.Eventually.of_forall (fun g => by
      simp only [RCLike.re_to_complex, Complex.ofReal_re]))
  rw [integral_complex_ofReal] at hI3
  have hR3 : ∫ g, (β g).toReal * ‖∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν‖ ^ 2 ∂(muG ε) =
      ((∫ m, ⟪v₁, σ (umat m) v₁⟫_ℂ ∂ν) * ((‖u‖ ^ 2 / d : ℝ) : ℂ)).re := by
    rw [← hI3, Complex.ofReal_re]
  have hvv : ∫ m, ⟪v₁, σ (umat m) v₁⟫_ℂ ∂ν = (Real.exp r : ℂ) * ∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν := by
    have key := integral_conj (Real.exp_pos r).le h1 (fun m => ⟪v, σ (umat m) v⟫_ℂ)
    rw [← key]
    congr 1; funext m
    rw [hv₁, im, hmul (x * m) x⁻¹]; rfl
  have hfun : (fun g => (β g).toReal * ‖∫ m, ⟪v, σ (umat (m * (x * g))) u⟫_ℂ ∂ν‖ ^ 2) =
      fun g => Real.exp (-r) ^ 2 * ((β g).toReal * ‖∫ m, ⟪v₁, σ (umat (m * g)) u⟫_ℂ ∂ν‖ ^ 2) := by
    funext g
    rw [hA g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
  rw [hfun]
  refine ⟨hR.const_mul _, ?_⟩
  rw [integral_const_mul, hR3, hvv]
  have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
  calc _ = Real.exp (-r) * (Real.exp (-r) * Real.exp r) *
        ((∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re * (‖u‖ ^ 2 / d)) := by ring
    _ = _ := by rw [he, mul_one]
end GlobalTheory.TorusLip
