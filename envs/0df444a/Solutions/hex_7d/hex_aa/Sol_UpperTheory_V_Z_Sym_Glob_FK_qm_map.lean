-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.qm_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:25:54.287137+00:00
-- url     : https://prove2.me/submissions/b9770896-89f8-454d-bf5e-87f5609c7e5d

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_df.hex_99.Thm_UpperTheory_V_Z_Sym_Glob_FK_lmap_star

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
theorem _root_.solution (f : K →+* K') (a b : Lsq K Δ) : (qm a b).map (lmap f Δ) = qm (lmap f Δ a) (lmap f Δ b) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [qm, lmap_star]
end UpperTheory.V.Z.Sym.Glob.FK
