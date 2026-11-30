-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.lmap_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:21.940387+00:00
-- url     : https://prove2.me/submissions/1dc29902-531d-4b8f-bb8f-2dc88218f37b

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
theorem _root_.solution (f : K →+* K') : Function.Injective (lmap f Δ) := fun x y h => by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  exact QuadraticAlgebra.ext (f.injective h1) (f.injective h2)
end UpperTheory.V.Z.Sym.Glob.FK
