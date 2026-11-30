-- Prove2me | solution 1 for Montgomery.SignOK.neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:21:04.181806+00:00
-- url     : https://prove2.me/submissions/663524a7-521e-4276-baf0-5861430878b0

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
namespace SignOK
theorem _root_.solution {j : Fin r} {z : V → ℝ} {𝒜 : List ((Fin r → V) × ℝ)}
    {ℬ : List (V × V × ℝ)} (h : SignOK j (fun u => -z u) 𝒜 ℬ) :
    SignOK j z (negA 𝒜) (negB ℬ) := by
  refine ⟨fun p hp i hi => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.1 q hq i hi
    simp only at this ⊢
    linarith
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3⟩ := h.2 q hq
    simp only at h2 h3 ⊢
    exact ⟨h1, by linarith, by linarith⟩
end SignOK
end Montgomery
