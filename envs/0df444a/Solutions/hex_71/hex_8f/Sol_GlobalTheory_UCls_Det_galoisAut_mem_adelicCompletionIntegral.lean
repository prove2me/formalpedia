-- Prove2me | solution 1 for GlobalTheory.UCls.Det.galoisAut_mem_adelicCompletionIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:42.416698+00:00
-- url     : https://prove2.me/submissions/926f6bab-4191-44a4-9451-94eb73b7f097

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_86.hex_42.Thm_GlobalTheory_AdLat_Model_sg_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.Det
theorem _root_.solution (c : E ≃ₐ[F] E) {a : RA F E} (ha : a ∈ hat1 F {x : E | IsIntegral ℤ x}) :
    sg _ c a ∈ hat1 F {x : E | IsIntegral ℤ x} := by
  induction ha using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, s, hs, rfl⟩ := hz
    rw [Model.sg_tmul]
    exact AddSubgroup.subset_closure ⟨a, ha, c s, IsIntegral.map (c : E →+* E).toIntAlgHom hs, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
end GlobalTheory.UCls.Det
