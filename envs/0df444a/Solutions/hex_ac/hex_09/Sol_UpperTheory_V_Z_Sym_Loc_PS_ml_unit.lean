-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.ml_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:38.976079+00:00
-- url     : https://prove2.me/submissions/83032645-fd46-4aeb-8cc6-03f0a37bca32

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_4c.hex_b7.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_val
import Theorems.hex_a2.hex_ce.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_ml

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
theorem _root_.solution {S : Set (Etau K τ)} (h : ∃ s : Finset (Etau K τ), S = Submodule.span O (s : Set (Etau K τ)))
    (ε : Oˣ) (s : Kˣ) (hs : algebraMap O K ε = s) : ml (sc τ s) S = S := by
  obtain ⟨f, rfl⟩ := h
  ext w
  have e : (((sc τ s)⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w = (ε⁻¹ : Oˣ) • w := by
    rw [Units.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply O K (Etau K τ), map_units_inv, hs,
      ← map_inv, sc_val, Units.val_inv_eq_inv_val]
  rw [mem_ml, e]
  exact Submodule.smul_mem_iff' _ _
end UpperTheory.V.Z.Sym.Loc.PS
