-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.nU_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:40.411225+00:00
-- url     : https://prove2.me/submissions/c8b75513-422c-47d8-af3d-c5552f5103bf

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_4c.hex_b7.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_val
import Theorems.hex_9b.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (s : Kˣ) : nU (sc τ s) = s ^ 2 := by
  ext; simp [nU_val, sc_val]
end UpperTheory.V.Z.Sym.Loc.PS
