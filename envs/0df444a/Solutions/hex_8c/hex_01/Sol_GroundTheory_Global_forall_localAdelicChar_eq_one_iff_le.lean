-- Prove2me | solution 1 for GroundTheory.Global.forall_localAdelicChar_eq_one_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:33.216372+00:00
-- url     : https://prove2.me/submissions/0bcaa33a-e2d0-45c9-b6ee-1dc9742ea585

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_49.hex_17.Thm_GroundTheory_Global_localAdelicChar_eq_one_of_mem
import Theorems.hex_97.hex_0b.Thm_GroundTheory_Global_forall_localAdelicChar_mul_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (M : AddSubgroup (v.adicCompletion K))
    (hM : ∀ a ∈ v.adicCompletionIntegers K, ∀ x ∈ M, a * x ∈ M) :
    (∀ x ∈ M, localAdelicChar K v x = 1) ↔ M ≤ localInvDifferent v :=
  ⟨fun h x hx => (forall_localAdelicChar_mul_eq_one_iff v x).mp fun a ha => h _ (hM a ha x hx),
    fun h _ hx => localAdelicChar_eq_one_of_mem (h hx)⟩
end GroundTheory.Global
