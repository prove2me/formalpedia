-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.mt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:27:38.890135+00:00
-- url     : https://prove2.me/submissions/ca909f12-b947-45e5-9db3-4c155929c2e8

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Theorems.hex_b4.hex_58.Thm_UpperTheory_V_Z_Sym_Glob_mem_DX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {K : Type} [Field K]
variable {Δ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (g : DX Δ) : mt g ∈ Dm Δ := mem_DX.1 g.2
end UpperTheory.V.Z.Sym.Glob
