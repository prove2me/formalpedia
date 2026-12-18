-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.isCompact_KG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:21:18.927776+00:00
-- url     : https://prove2.me/submissions/1c075908-3e9f-45ee-ad27-1af638401ef9

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution : IsCompact (KG G : Set (LG G)) := by
  show IsCompact ((Subgroup.pi Set.univ fun a => KO k (Fin (G.d a)) : Subgroup (LG G)) : Set (LG G))
  rw [Subgroup.coe_pi]
  exact isCompact_univ_pi fun _ => GlobalTheory.SplitFlip.isCompact_KO
end UpperTheory.TNZ.Grp.P_spUniq
