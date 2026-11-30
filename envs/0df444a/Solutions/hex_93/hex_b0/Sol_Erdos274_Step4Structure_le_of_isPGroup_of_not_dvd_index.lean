-- Prove2me | solution 1 for Erdos274.Step4Structure.le_of_isPGroup_of_not_dvd_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:12.841191+00:00
-- url     : https://prove2.me/submissions/f695344e-b682-4458-94b4-269d89fe96e6

module
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Mathlib.GroupTheory.Sylow
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Structure
open CyclotomicBlock
universe u
variable {G : Type u} [Group G] [Finite G]
namespace Erdos274.Step4Structure
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {T N : Subgroup G}
    [N.Normal] (hT : IsPGroup p T) (hN : ¬ p ∣ N.index) : T ≤ N := by
  have hTm : IsPGroup p (T.map (QuotientGroup.mk' N)) := hT.map _
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hTm
  have hdvd : Nat.card (T.map (QuotientGroup.mk' N)) ∣ N.index :=
    Subgroup.card_subgroup_dvd_card _
  rcases k with _ | k
  · rw [pow_zero] at hk
    rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff]
    exact Subgroup.eq_bot_of_card_eq _ hk
  · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans (hk ▸ hdvd)) hN
end Erdos274.Step4Structure
