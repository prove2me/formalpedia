-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.OE.int_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:28:27.589284+00:00
-- url     : https://prove2.me/submissions/40805e96-e26c-471d-af42-546b1b20f36a

import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_39.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_BilinearSmul_BSmulRight
import Theorems.hex_d3.hex_67.Thm_UpperTheory_V_Z_Sym_Loc_descent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.OE
open IsLocalRing QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.OE
theorem _root_.solution (L : IsLoc O Δ) {x : Lsq K Δ} (h : IsInt O x) : IsInt O (star x) := by
  obtain ⟨ε, s, hs0, hΔ⟩ := L.even
  exact (descent O K Δ L s⁻¹ ε (by rw [hΔ]; field_simp) x).2 h
end UpperTheory.V.Z.Sym.Loc.OE
