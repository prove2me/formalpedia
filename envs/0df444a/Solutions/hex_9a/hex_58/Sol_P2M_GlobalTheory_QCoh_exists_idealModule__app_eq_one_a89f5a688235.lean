-- Prove2me | solution 1 for P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_one_a89f5a688235
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:18:36.949055+00:00
-- url     : https://prove2.me/submissions/119daabb-28b6-4af9-8773-e3ef0edc7e81

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_0a.hex_3a.Thm_P2M_GlobalTheory_QCoh_exists_idealModule__app_eq_iff_35f46d49758c
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM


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
variable {X : Scheme.{0}} {L M : LB X} {J : X.Modules}
namespace GlobalTheory
namespace QCoh
theorem _root_.solution (I : X.IdealSheafData) {V : X.Opens}
    (hV : ∀ x ∈ V, x ∉ I.support) :
    ∃ t, structureModuleSectionsEquiv V ((idealModuleι I).app V t) = 1 := by
  rw [exists_idealModuleι_app_eq_iff]
  have e : I.subschemeι ⁻¹ᵁ V = ⊥ :=
    eq_bot_iff.2 fun z hz => (hV _ hz (I.range_subschemeι.le ⟨z, rfl⟩)).elim
  have : Subsingleton Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) := by
    rw [e]
    infer_instance
  exact Subsingleton.elim _ _
end QCoh
end GlobalTheory
