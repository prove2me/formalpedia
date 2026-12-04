-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.exists_ideleSymbol_eq_restrictNormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:59:31.20948+00:00
-- url     : https://prove2.me/submissions/39ebfcf2-3aca-436b-8fef-1a1d2c51a981

import Mathlib
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Theorems.hex_12.hex_bb.Thm_GroundTheory_Global_CyclotomicSymbol_restrictNormal_restrictHom
import Theorems.hex_b9.hex_a6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_ideleNorm
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_0f.hex_e0.Thm_GroundTheory_Global_ideleSymbol_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield
variable (K F : FiniteSubfield)
variable [IsGalois ℚ F.1]
variable [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution {g : ℚ̄ ≃ₐ[ℚ] ℚ̄} (hg : g ∈ K.1.fixingSubgroup) :
    ∃ x : IdeleGroup K.1, ideleSymbol ℚ F.1 (ideleNorm ℚ K.1 x) = g.restrictNormal F.1 := by
  obtain ⟨x, hx⟩ := ideleSymbol_surjective (K := K.1) (L := (compositum K F).1)
    (restrictHom (E := compositum K F) ⟨g, hg⟩)
  refine ⟨x, ?_⟩
  rw [ideleSymbol_ideleNorm, hx, restrictNormal_restrictHom]
end GroundTheory.Global.CyclotomicSymbol
