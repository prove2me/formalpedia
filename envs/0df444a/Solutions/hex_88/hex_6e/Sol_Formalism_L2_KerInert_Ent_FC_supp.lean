-- Prove2me | solution 1 for Formalism.L2.KerInert.Ent.FC_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:31:19.516654+00:00
-- url     : https://prove2.me/submissions/7b7e2e70-fb9c-4ae8-894a-7cfaa1b97ec0

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Theorems.hex_c9.hex_0c.Thm_Formalism_L2_KerInert_Ent_PhB_supp
import Theorems.hex_83.hex_74.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_map_mem
import Theorems.hex_63.hex_87.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_expS_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))
namespace Formalism.L2.KerInert.Ent
theorem _root_.solution (j : ℕ) (v : X.Pl) : FC X be j v ∈ Gen.SuppOn (en_pi X j) v :=
  Gen.map_mem _ (en_expS_supp _ v (Subring.neg_mem _ (PhB_supp X be j v)))
end Formalism.L2.KerInert.Ent
