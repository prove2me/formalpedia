-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.cG_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:31:59.342129+00:00
-- url     : https://prove2.me/submissions/1e65e91e-ea67-48e7-92f4-c5c34a84b84b

import Definitions.hex_68.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_WtMain
import Definitions.hex_d3.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_LevelTwoFiniteIndex
import Definitions.hex_c8.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ToUnitsTheta
import Theorems.hex_d3.hex_c8.Thm_UpperTheory_V_Z_Sym_Wt_toUnits_theta
import Theorems.hex_c2.hex_f5.Thm_UpperTheory_V_Z_Sym_Wt_wtMain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K I : Type} [Field K] [Fintype I] {Δ : K} (em : I → Lsq K Δ →+* ℂ) (j : ℕ)
variable {j}
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution (hj : 1 ≤ j) (γ : U3 Δ) (v : VG I j) : thG I j (cG em j γ v) = cG em j (theta Δ γ) (thG I j v) := by
  have := LinearMap.congr_fun ((wtMain _ I em j hj).th_rep (Unitary.toUnits γ)) v
  rw [← toUnits_theta] at this
  exact this
end UpperTheory.V.Z.Sym.Wt
