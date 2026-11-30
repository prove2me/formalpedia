-- Prove2me | solution 1 for GroundTheory.LocalField.restrictNormal_eq_frobenius_of_mk_eq_localReciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:47.582359+00:00
-- url     : https://prove2.me/submissions/b9433031-5c33-4488-85c3-244a3de01fb4

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Theorems.hex_b7.hex_55.Thm_GroundTheory_LocalField_unramifiedDegree_of_mk_eq_localReciprocityLimit
import Theorems.hex_7e.hex_1a.Thm_GroundTheory_LocalField_restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
open ProfiniteInteger
namespace GroundTheory.LocalField
theorem _root_.solution {π : Kˣ}
    (hπ : ord (π : K) = 1) {g : Ω ≃ₐ[K] Ω}
    (hg : (g : TopologicalAbelianization (Ω ≃ₐ[K] Ω)) = localReciprocityLimit K Ω π) :
    g.restrictNormal (maximalUnramifiedExtension K Ω) = maximalUnramifiedExtensionFrobenius K Ω := by
  rw [restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff,
    unramifiedDegree_of_mk_eq_localReciprocityLimit hg, hπ, Int.cast_one]
end GroundTheory.LocalField
