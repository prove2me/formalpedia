-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.ramUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:30:42.47027+00:00
-- url     : https://prove2.me/submissions/19ce2a59-f9b7-4ecf-b076-ae2653e13a86

import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Definitions.hex_39.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsUnitOneAddGenerator
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_RamUnit
import Theorems.hex_50.hex_d1.Thm_UpperTheory_V_Z_Sym_Loc_IsLoc_even_of_norm
import Theorems.hex_a4.hex_5e.Thm_UpperTheory_V_Z_Sym_Loc_IsLoc_exists_nonsq
import Theorems.hex_1f.hex_5d.Thm_UpperTheory_V_Z_Sym_Loc_IsLoc_two_ne
import Theorems.hex_02.hex_cd.Thm_UpperTheory_V_Z_Sym_Loc_nm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.RamUnit := by
  intro O K _ _ _ _ _ Δ L D h0 hD
  obtain ⟨ε, hε⟩ := L.exists_nonsq
  refine ⟨ε, if_neg fun h => ?_⟩
  obtain ⟨a, b, e⟩ := nm_symm h0 L.two_ne h (ε.isUnit.map _).ne_zero
  exact hD (e ▸ L.even_of_norm ε hε (e ▸ h0))
end UpperTheory.V.Z.Sym.Loc
