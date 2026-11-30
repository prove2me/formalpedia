-- Prove2me | solution 1 for GlobalTheory.SgInf.TruncNorm.sum_norm_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:55:35.904174+00:00
-- url     : https://prove2.me/submissions/e1cd79f8-9279-47fd-9697-2c47b735e430

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
import Theorems.hex_c2.hex_b0.Thm_GlobalTheory_SgInf_TruncNorm_sum_inner_self
import Theorems.hex_8f.hex_2f.Thm_GlobalTheory_SgInf_TruncNorm_isUnit_det_of_mem
import Theorems.hex_75.hex_fd.Thm_GlobalTheory_SgInf_TruncNorm_ae_mem
import Theorems.hex_e2.hex_cb.Thm_GlobalTheory_SgInf_TruncNorm_integral_sub_var
import Theorems.hex_f2.hex_02.Thm_GlobalTheory_SgInf_TruncNorm_inner_inv_left
import Theorems.hex_1b.hex_26.Thm_GlobalTheory_SgInf_TruncNorm_rep_mul_apply
import Theorems.hex_ac.hex_19.Thm_GlobalTheory_SgInf_TruncNorm_aesm_of_continuousOn
import Theorems.hex_b8.hex_9f.Thm_GlobalTheory_SgInf_TruncNorm_continuousOn_rep_inv
import Theorems.hex_64.hex_28.Thm_GlobalTheory_SgInf_TruncNorm_aesm_rep_inv
import Theorems.hex_2f.hex_cd.Thm_GlobalTheory_SgInf_TruncNorm_ae_norm_rep_inv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FormalDegreeHaarQuotient_isUnit_det_of_mem
import Theorems.hex_ac.hex_bb.Thm_GlobalTheory_SgInf_of_rmulM
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {k r : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace GlobalTheory.SgInf.TruncNorm
theorem _root_.solution [CompleteSpace H] {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)}
    (hμ : IsHaarOn S μ) (hU : IsUnimod S μ) {Om : Set (Mt k r)} (hO : MeasurableSet Om) (hfin : μ Om < ⊤)
    {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn S σ) {P : Mat k r → (Wp →L[ℂ] Wp)} (hP : IsURepOn S P)
    (y : H) (ξ : Wp) (hy : Integrable (fun p : Mt k r => coef σ y y (Matrix.of p)) μ)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ Wp) :
    ∑ i, ⟪∫ s in Om, ⟪P (Matrix.of s)⁻¹ ξ, e i⟫_ℂ • σ (Matrix.of s)⁻¹ y ∂μ,
        ∫ s in Om, ⟪P (Matrix.of s)⁻¹ ξ, e i⟫_ℂ • σ (Matrix.of s)⁻¹ y ∂μ⟫_ℂ =
      ∫ p, ((μ {s | s ∈ Om ∧ lmulM (Matrix.of p) s ∈ Om}).toReal : ℂ) *
        (coef σ y y (Matrix.of p) * ⟪ξ, P (Matrix.of p)⁻¹ ξ⟫_ℂ) ∂μ := by
  haveI := hμ.1
  haveI : IsFiniteMeasure (μ.restrict Om) := isFiniteMeasure_restrict.2 hfin.ne
  have hu := aesm_rep_inv hS hμ hσ y Om
  have ha := aesm_rep_inv hS hμ hP ξ Om
  have huC := ae_norm_rep_inv hS hμ hσ y Om
  have haD := ae_norm_rep_inv hS hμ hP ξ Om
  have hf : Integrable (fun p : Mt k r => coef σ y y (Matrix.of p) * ⟪ξ, P (Matrix.of p)⁻¹ ξ⟫_ℂ) μ := by
    refine hy.mul_bdd (c := ‖ξ‖ * ‖ξ‖) (aestronglyMeasurable_const.inner
      (aesm_of_continuousOn hS hμ (continuousOn_rep_inv hS hP ξ))) ?_
    filter_upwards [ae_mem hμ] with s hs
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hP.2.1 _ (hS.2.2.2.2 _ hs)]
  rw [sum_inner_self e hu ha huC haD, ← integral_sub_var hS hμ hU hO hfin hf, integral_prod_symm]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem hμ)] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_mem hμ)] with s hs
    have hti := hS.2.2.2.2 _ ht
    have hsi := hS.2.2.2.2 _ hs
    rw [of_rmulM, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_mem (hS.1 ht)),
      coef, rep_mul_apply hσ hs hti, rep_mul_apply hP ht hsi, inner_inv_left hS hσ hs,
      inner_inv_left hS hP ht]
  · refine Integrable.of_bound ((hu.comp_fst.inner (𝕜 := ℂ) hu.comp_snd).mul
      (ha.comp_snd.inner (𝕜 := ℂ) ha.comp_fst)) (‖y‖ * ‖y‖ * (‖ξ‖ * ‖ξ‖)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae huC, Measure.quasiMeasurePreserving_fst.ae haD,
        Measure.quasiMeasurePreserving_snd.ae huC, Measure.quasiMeasurePreserving_snd.ae haD]
        with p h1 h2 h3 h4
    rw [norm_mul]
    gcongr
    · exact (norm_inner_le_norm _ _).trans (by gcongr)
    · exact (norm_inner_le_norm _ _).trans (by gcongr)
end GlobalTheory.SgInf.TruncNorm
