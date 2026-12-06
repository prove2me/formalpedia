-- Prove2me | solution 1 for GroundTheory.Global.ord_eq_one_of_valued_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:47.786484+00:00
-- url     : https://prove2.me/submissions/a300eb8a-25b3-4c26-980e-0a686494cbcd

import Mathlib
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff
import Theorems.hex_ef.hex_65.Thm_GroundTheory_Global_valued_adicCompletion_surjective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set GroundTheory.LocalField
open scoped WithZero
open GroundTheory GroundTheory.Global
open IdeleGroup SemiLocal ValuativeRel
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution {π : v.adicCompletion K}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) : ord π = 1 := by
  have hle : π ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  let x : v.adicCompletionIntegers K := ⟨π, hle⟩
  have hU : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      (x : v.adicCompletion K) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (valued_adicCompletion_surjective v)]
    exact hπ
  have hx : Irreducible x :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer x).2
      (Valuation.IsUniformizer.is_generator (π := x) hU)
  let e : v.adicCompletionIntegers K ≃* 𝒪[v.adicCompletion K] :=
    { toFun := fun a ↦ ⟨a, (mem_valuationInteger_iff v _).2 a.2⟩
      invFun := fun a ↦ ⟨a, (mem_valuationInteger_iff v _).1 a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ord_uniformizer (hx.map e)
end GroundTheory.Global
