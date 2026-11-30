-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.sc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:27:47.586993+00:00
-- url     : https://prove2.me/submissions/c99edb98-9aab-4ce6-b0a5-d626d2012e09

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_70.hex_03.Thm_UpperTheory_V_Z_Sym_Loc_PS_quo_sc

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
theorem _root_.solution (s : Kˣ) : sc τ s ∈ Cint O τ := by
  show IsIntegral O (quo (sc τ s)) ∧ IsIntegral O (quo (sc τ s)⁻¹)
  refine ⟨?_, ?_⟩
  · rw [quo_sc]
    exact isIntegral_one
  · rw [← map_inv, quo_sc]
    exact isIntegral_one
end UpperTheory.V.Z.Sym.Loc.PS
