-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_finite_eq_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:05:58.641159+00:00
-- url     : https://prove2.me/submissions/362cc8a6-767f-428d-86ad-7f1cdc5c48a2

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_14.hex_05.Thm_GroundTheory_Automorphic_eq_natCast_mul_of_mem_scaledUnipFD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}
namespace GroundTheory.Automorphic
theorem _root_.solution (hM : 0 < M) {X : UPos n r → 𝔸[K]}
    (hX : X ∈ scaledUnipFD K n r M) (p : UPos n r) :
    ∃ a ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K,
      (X p).2 = (M : FiniteAdeleRing (𝓞 K) K) * a := by
  obtain ⟨h1, h2⟩ := eq_natCast_mul_of_mem_scaledUnipFD hM hX p
  refine ⟨(algebraMap K 𝔸[K] ((M : K)⁻¹) * X p).2, h2.2, ?_⟩
  conv_lhs => rw [h1]
  rfl
end GroundTheory.Automorphic
