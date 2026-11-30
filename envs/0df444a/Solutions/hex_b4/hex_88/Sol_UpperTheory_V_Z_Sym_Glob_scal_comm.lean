-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.scal_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:12.442822+00:00
-- url     : https://prove2.me/submissions/dfea96e5-5b6a-4b85-8c6d-53c844206447

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul
import Theorems.hex_07.hex_87.Thm_UpperTheory_V_Z_Sym_Glob_dx_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Z.Sym.Loc QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {K K' : Type} [Field K] [Field K'] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {z : Kˣ} {s : DX Δ} (h : IsScal z s) (y : DX Δ) : s * y = y * s := by
  refine dx_ext ?_
  change mt s * mt y = mt y * mt s
  rw [h]
  exact (scalar_commute _ (fun _ => Commute.all _ _) _).eq
end UpperTheory.V.Z.Sym.Glob
