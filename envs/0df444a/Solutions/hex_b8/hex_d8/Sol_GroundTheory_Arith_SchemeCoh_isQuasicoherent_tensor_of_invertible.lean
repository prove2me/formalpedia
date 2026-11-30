-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isQuasicoherent_tensor_of_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:23:06.438591+00:00
-- url     : https://prove2.me/submissions/0db0c429-dfca-4df2-88a5-ceac5b086ba3

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Theorems.hex_b2.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_smul
import Theorems.hex_51.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_res
import Theorems.hex_75.hex_53.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_bijective
import Theorems.hex_47.hex_79.Thm_GroundTheory_Arith_SchemeCoh_exists_affineCover_basis
import Theorems.hex_d4.hex_27.Thm_GroundTheory_Arith_SchemeCoh_iSup_eq_top_of_self_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (M : X.Modules) [M.IsQuasicoherent]
    (hL : IsInvertibleSheaf L) : (M ⊗ L).IsQuasicoherent := by
  obtain ⟨V, s, hV, hx, hs⟩ := exists_affineCover_basis hL
  refine isQuasicoherent_of_affineCover (M ⊗ L) V hV (iSup_eq_top_of_self_mem hx) ?_ ?_
  · intro i f m
    obtain ⟨n, rfl⟩ := (tensorBasisMap_bijective (M := M) (hs i) (X.basicOpen_le f)).2 m
    obtain ⟨e, n', hn'⟩ := qcoh_exists_res_eq M (hV i) f n
    refine ⟨e, tensorBasisMap M L (s i) le_rfl n', ?_⟩
    rw [tensorBasisMap_res, hn', tensorBasisMap_smul]
  · intro i f m hm
    obtain ⟨n, rfl⟩ := (tensorBasisMap_bijective (M := M) (hs i) (le_refl (V i))).2 m
    rw [tensorBasisMap_res] at hm
    have hn : resF M (X.basicOpen_le f) n = 0 :=
      (injective_iff_map_eq_zero _).1 (tensorBasisMap_bijective (M := M) (hs i) _).1 _ hm
    obtain ⟨e, he⟩ := qcoh_exists_pow_smul_eq_zero M (hV i) f n hn
    exact ⟨e, by rw [← tensorBasisMap_smul, he, map_zero]⟩
end GroundTheory.Arith.SchemeCoh
