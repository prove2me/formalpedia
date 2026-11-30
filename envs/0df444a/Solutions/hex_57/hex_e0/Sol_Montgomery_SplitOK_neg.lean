-- Prove2me | solution 1 for Montgomery.SplitOK.neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:20:28.203716+00:00
-- url     : https://prove2.me/submissions/3bdd65e2-0b7f-45eb-989a-86df4dfa5394

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
namespace SplitOK
theorem _root_.solution {v : V} {j : Fin r} {𝒜 : List ((Fin r → V) × ℝ)} {ℬ : List (V × V × ℝ)}
    (h : SplitOK G part v j 𝒜 ℬ) : SplitOK G part v j (negA 𝒜) (negB ℬ) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, hij, h1, h2⟩ := h.2 q hq
    exact ⟨i, hij, h2, h1⟩
end SplitOK
end Montgomery
