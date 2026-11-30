-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:57.833914+00:00
-- url     : https://prove2.me/submissions/a4d20232-5421-4453-be3b-7dadc579551a

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_RealPlaceCompare_act_mul
import Theorems.hex_27.hex_f6.Thm_GlobalTheory_RealPlaceCompare_act_one
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_RealPlaceCompare_emb_mul
import Theorems.hex_dc.hex_14.Thm_GlobalTheory_RealPlaceCompare_lintegral_inv_cd
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution (c : CDHaar) {x₀ : PerpendicularEmbedding.Sp P Q} (h0 : PerpendicularEmbedding.qf x₀ ≠ 0)
    {A : Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ} {j : UpqT P' Q' → UpqT P Q}
    (h : PerpendicularEmbedding.IsPerpEmb x₀ A j) (hr : Set.range j = {g | PerpendicularEmbedding.act g x₀ = x₀})
    {a b : UpqT P Q} (hab : PerpendicularEmbedding.act a x₀ = PerpendicularEmbedding.act b⁻¹ x₀) (f : UpqT P Q → ℝ≥0∞) :
    ∫⁻ g', f (a * j g')⁻¹ ∂(c.cd P' Q') = ∫⁻ g', f (j g' * b) ∂(c.cd P' Q') := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P' Q'
  haveI := c.haar P' Q'
  let J : UpqT P' Q' →* UpqT P Q := MonoidHom.mk' j (emb_mul h0 h)
  obtain ⟨k, hk⟩ : b * a ∈ Set.range j := by
    rw [hr]; change PerpendicularEmbedding.act (b * a) x₀ = x₀
    rw [act_mul, hab, ← act_mul, mul_inv_cancel, act_one]
  rw [← lintegral_inv_cd c (fun g' => f (j g' * b)),
    ← lintegral_mul_left_eq_self (fun g' => f (j g'⁻¹ * b)) k]
  refine lintegral_congr fun g => ?_
  have : j (k * g)⁻¹ = (j k * j g)⁻¹ := by rw [← emb_mul h0 h]; exact map_inv J _
  rw [this, hk]; group
end GlobalTheory.RealPlaceCompare
