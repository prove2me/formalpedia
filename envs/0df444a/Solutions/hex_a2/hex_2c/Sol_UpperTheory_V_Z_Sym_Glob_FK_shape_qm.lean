-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.shape_qm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:38.389356+00:00
-- url     : https://prove2.me/submissions/76e0d849-84c8-4428-84e6-861da78b1746

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution (a b : Lsq K Δ) : Shape (qm a b) := ⟨rfl, rfl⟩
end UpperTheory.V.Z.Sym.Glob.FK
