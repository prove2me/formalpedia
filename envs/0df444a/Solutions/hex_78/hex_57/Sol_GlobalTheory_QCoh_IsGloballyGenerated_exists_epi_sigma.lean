-- Prove2me | solution 1 for GlobalTheory.QCoh.IsGloballyGenerated.exists_epi_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:30.019122+00:00
-- url     : https://prove2.me/submissions/ed19199e-86dd-4ced-a92d-1d7507a47daa

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f2.hex_1f.Thm_GlobalTheory_Twist_epi_map_iff
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_Twist_preservesColimits_twistFunctor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
open QCoh Twist
variable {X : Scheme.{0}} {L M : LB X} {F : X.Modules}
namespace GlobalTheory
namespace QCoh.IsGloballyGenerated
theorem _root_.solution (hL : L.IsLB) {n : ℤ}
    (h : IsGloballyGenerated (twistZ F L n)) :
    ∃ (k : ℕ) (φ : (∐ fun _ : Fin k => toMod (lbZPow L (-n))) ⟶ F), Epi φ := by
  obtain ⟨k, s, hs⟩ := isGloballyGenerated_iff_spanStalks.1 h
  have := (epi_sectionsHom_iff s).2 hs
  have hL' := isLB_lbZPow hL (-n)
  have := (epi_map_iff hL' (sectionsHom s)).2 this
  have := preservesColimits_twistFunctor hL'
  let e : (∐ fun _ : Fin k => toMod (lbZPow L (-n))) ≅
      GlobalTheory.twist (freeModule X (Fin k)) (lbZPow L (-n)) :=
    Sigma.mapIso (fun _ => (unitTwistIso (lbZPow L (-n))).symm) ≪≫
      (PreservesCoproduct.iso (twistFunctor (lbZPow L (-n))) fun _ : Fin k => structureModule X).symm
  exact ⟨k, e.hom ≫ Twist.map _ (sectionsHom s) ≫ (twistZAddIso F hL (add_neg_cancel n)).hom ≫
    (twistZZeroIso F hL).inv, inferInstance⟩
end QCoh.IsGloballyGenerated
end GlobalTheory
