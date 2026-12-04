-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDictK.nat_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:51:48.047349+00:00
-- url     : https://prove2.me/submissions/eb8a7171-e824-4e5e-973c-5b3145af8bbf

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_ea.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_KeyLemmaStatement
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open LatDictK
open Formalism.L2.SG.Pf.LatDictK
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.LatDictK
theorem _root_.solution (g : ℕ) : ∀ m : ℕ, 0 < m → ∃ c d : ℕ, m = c * d ∧ Nat.Coprime c g ∧ d ∣ g ^ m :=
  _root_.UpperTheory.Reformulated.B.ExistsCoprimeMulDvdPow.main g
end Formalism.L2.SG.Pf.LatDictK
