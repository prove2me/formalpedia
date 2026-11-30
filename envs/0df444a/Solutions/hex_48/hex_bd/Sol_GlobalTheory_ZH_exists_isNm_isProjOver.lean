-- Prove2me | solution 1 for GlobalTheory.ZH.exists_isNm_isProjOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:24:21.638894+00:00
-- url     : https://prove2.me/submissions/9ce5b58c-ef94-4d64-9502-72fde8dca7df

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_99.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveClosureIsProjOverStatement
import Definitions.hex_c9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsIntegralMulPowOfSubalgebra
import Definitions.hex_fb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNmOfIsClVeronese
import Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
import Theorems.hex_83.hex_d1.Thm_GlobalTheory_ZH_exists_mul_isIntegral_chart
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_82.hex_37.Thm_GlobalTheory_T_exists_projectiveClosure_isProjOver
import Theorems.hex_a1.hex_63.Thm_GlobalTheory_ZH_isNm_of_isCl_veronese
import Theorems.hex_54.hex_ff.Thm_GlobalTheory_exists_tuple_normalisation_charts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
namespace GlobalTheory.ZH
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [IsDedekindDomain o] [CharZero Ω], Function.Injective (algebraMap o Ω) → ∀ (J : Type) [Fintype J] (t : J → Ω), (∃ i, t i ≠ 0) → Module.Finite (Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j, x = t j / t i})) Ω → ∃ M : RatModel o Ω, M.IsNm t ∧ IsProjOver M.s := by
  intro o Ω _ _ _ _ _ hinj J _ t ht hfin
  obtain ⟨e, n, z, he, hk, hint, hsum⟩ := GlobalTheory.exists_tuple_normalisation_charts o Ω hinj J t ht hfin
  obtain ⟨i, hi⟩ := ht
  obtain ⟨k, hzk⟩ := hk i
  have hL : ∀ y ∈ Algebra.adjoin o (Set.range fun l => z l / t i ^ e),
      y ∈ Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j, x = z j / z i}) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Subfield.subset_closure (Or.inr ⟨k, j, by rw [hzk]⟩)
    | algebraMap a => exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨M, hM, hP⟩ := GlobalTheory.T.exists_projectiveClosure_isProjOver o Ω n z ⟨k, by rw [hzk]; exact pow_ne_zero _ hi⟩ (by
    refine top_unique fun x _ => ?_
    obtain ⟨a, ha, ha0, h⟩ := exists_mul_isIntegral_chart t hi hfin x
    have h1 := hL _ ((hint i hi _).2 h)
    have h2 := hL _ ((hint i hi a).2 (isIntegral_algebraMap
      (R := Algebra.adjoin o (Set.range fun j => t j / t i)) (x := ⟨a, ha⟩)))
    have h3 := div_mem h1 h2
    rwa [mul_div_cancel_left₀ _ ha0] at h3)
  exact ⟨M, isNm_of_isCl_veronese o Ω M J t e n z he hM hk hint hsum, hP⟩
end GlobalTheory.ZH
