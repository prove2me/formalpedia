-- Prove2me | solution 1 for GlobalTheory.MoyalPointwise.measurePreserving_pq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:29:46.120418+00:00
-- url     : https://prove2.me/submissions/396ff9a0-f577-40b6-b983-14bef35eeb80

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_88.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCoeffContinuousRapidDecayStatement
import Definitions.hex_d2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelation
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.MoyalPointwise
open Complex
open scoped Real RealInnerProductSpace FourierTransform
variable {l : Type} [Fintype l]
namespace GlobalTheory.MoyalPointwise
theorem _root_.solution :
    MeasurePreserving (fun w : l ⊕ l → ℝ => (pPart w, qPart w)) volume volume ∧
      MeasurableEmbedding (fun w : l ⊕ l → ℝ => (pPart w, qPart w)) := by
  let e : (l ⊕ l → ℝ) ≃ᵐ EuclideanSpace ℝ l × EuclideanSpace ℝ l :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : l ⊕ l => ℝ)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (l → ℝ)) (MeasurableEquiv.toLp 2 (l → ℝ)))
  have he : ⇑e = fun w : l ⊕ l → ℝ => (pPart w, qPart w) := rfl
  rw [← he]
  refine ⟨?_, e.measurableEmbedding⟩
  exact ((PiLp.volume_preserving_toLp l).prod (PiLp.volume_preserving_toLp l)).comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : l ⊕ l => ℝ))
end GlobalTheory.MoyalPointwise
