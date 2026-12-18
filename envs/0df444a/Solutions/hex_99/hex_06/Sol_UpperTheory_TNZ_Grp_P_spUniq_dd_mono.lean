-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.dd_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:23:51.090344+00:00
-- url     : https://prove2.me/submissions/5e158ff8-e0c6-47c0-bdf1-bcd6b992b200

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (I : Representation ℂ (GL (Fin n) k) V)
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution [FiniteDimensional ℂ ↥(G.etaSp (jacU G.e I))] {X Y : Subrepresentation I} (h : X ≤ Y) :
    dd G I X ≤ dd G I Y := by
  have : FiniteDimensional ℂ ↥(img G I Y ⊓ G.etaSp (jacU G.e I)) := Submodule.finiteDimensional_of_le inf_le_right
  exact Submodule.finrank_mono (inf_le_inf_right _ (Submodule.map_mono fun x hx => h hx))
end UpperTheory.TNZ.Grp.P_spUniq
