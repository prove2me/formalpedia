-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.cls_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:32:39.694809+00:00
-- url     : https://prove2.me/submissions/8dc3714c-6e05-44e1-b566-c09a8dcdc567

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_4b.hex_2e.Thm_UpperTheory_V_Z_Sym_Loc_PS_unit_of_sq
import Theorems.hex_f2.hex_a2.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_key
import Theorems.hex_ac.hex_09.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_unit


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
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (L : IsLoc O Δ) (t : Kˣ) : Set.InjOn (cls τ) (Gs O τ t 1) := by
  intro S h S' h' e
  obtain ⟨s, ε, hs, hε⟩ := cls_key L h h' e
  obtain ⟨u, hu⟩ := unit_of_sq L (s := s) (ε := ε) (mul_right_cancel₀ t.ne_zero (by rw [one_mul]; exact hε))
  rw [hs, ml_unit h'.1.fg u s hu]
end UpperTheory.V.Z.Sym.Loc.PS
