-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:40.653626+00:00
-- url     : https://prove2.me/submissions/9b4c2b6a-3bb8-412d-b85d-b4519da76985

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_85.hex_0b.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_one
import Theorems.hex_70.hex_ac.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_cls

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
theorem _root_.solution {S S' : Set (Etau K τ)} (h : cls τ S = cls τ S') : ∃ s : Kˣ, S = ml (sc τ s) S' := by
  have hS : S ∈ cls τ S := mem_cls.2 ⟨1, by rw [map_one, ml_one]⟩
  rw [h] at hS
  exact mem_cls.1 hS
end UpperTheory.V.Z.Sym.Loc.PS
