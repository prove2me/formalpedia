-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:17.283193+00:00
-- url     : https://prove2.me/submissions/f44dd9d7-ebd4-43c5-a2cb-f68943f059a3

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Theorems.hex_f7.hex_41.Thm_GlobalTheory_WeilDeligne_pow_mem_of_degree_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U : ℤ → Submodule K V}
  {N : End K V}
namespace GlobalTheory.WeilDeligne
theorem _root_.solution (hN : ∀ d, ∀ v ∈ U d, N v ∈ U (d + 2))
    (hb : ∀ i : ℕ, Set.BijOn (N ^ i) (U (-i)) (U i)) {m : ℕ} {d e : ℤ}
    (hd : (m : ℤ) ≤ d) (he : d = e + 2 * m) {v : V} (hv : v ∈ U d) :
    ∃ u ∈ U e, (N ^ m) u = v := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, d = ((m + c : ℕ) : ℤ) := ⟨(d - m).toNat, by omega⟩
  rw [hc] at hv
  obtain ⟨u, hu, rfl⟩ := (hb (m + c)).2.2 hv
  refine ⟨(N ^ c) u, pow_mem_of_degree_two hN c (by omega) hu, ?_⟩
  rw [pow_add, End.mul_apply]
end GlobalTheory.WeilDeligne
