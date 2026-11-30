-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.qm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:24:37.513534+00:00
-- url     : https://prove2.me/submissions/7737ec9e-38ee-4796-9e14-0a1a7e0035b4

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_a2.hex_2c.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_qm
import Theorems.hex_a4.hex_48.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_star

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
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {a b : Lsq K Δ} (ha : IsIntegral O a) (hb : IsIntegral O b) : qm a b ∈ RL Δ O := by
  refine ⟨shape_qm a b, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [qm]
  exacts [ha, hb, int_star O hb, int_star O ha]
end UpperTheory.V.Z.Sym.Glob.FK
