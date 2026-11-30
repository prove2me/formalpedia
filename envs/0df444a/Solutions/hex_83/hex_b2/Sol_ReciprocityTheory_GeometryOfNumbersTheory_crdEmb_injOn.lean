-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.crdEmb_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:08.354617+00:00
-- url     : https://prove2.me/submissions/67ef4b34-a348-4255-8762-554b25b376df

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Theorems.hex_9e.hex_7c.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sum_crd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution {r : ℕ} {v : Fin r → V} (hli : LinearIndependent K v) {x y : V}
    (hx : x ∈ Submodule.span K (Set.range v)) (hy : y ∈ Submodule.span K (Set.range v))
    (h : crdEmb hli x = crdEmb hli y) : x = y := by
  have h1 : crd hli x = crd hli y := by
    funext i
    have h2 := congrFun h i
    simp only [crdEmb_apply] at h2
    exact mixedEmbedding_injective K h2
  rw [← sum_crd hli hx, ← sum_crd hli hy, h1]
end ReciprocityTheory.GeometryOfNumbersTheory
