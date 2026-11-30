-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.en_ThZA_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:10:27.390432+00:00
-- url     : https://prove2.me/submissions/39b1477e-7a1e-4245-bd68-edb8ec3b8cef

import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Theorems.hex_d7.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_coordZA_hs
import Theorems.hex_db.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_coordZA_supp
import Theorems.hex_2c.hex_7f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_subst_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (K' : Type) [Field K'] [Algebra (K0 p) K'] (j : ℕ) (v : X.Pl)
    {f : MvPowerSeries (X.EA j ⊕ X.EA j) K'} (hf : f ∈ Gen.SuppOn (en_pi X j) v) :
    X.ThZA K' j f ∈ Gen.SuppOn (Sigma.fst : X.ZA j → X.Pl) v :=
  Gen.subst_mem (en_coordZA_hs X K' j) hf fun s hs => hs ▸ en_coordZA_supp X K' j s
end Formalism.MainNotions.FormalGroupSystem.Pf
