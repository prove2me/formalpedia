-- Prove2me | solution 1 for FlowAllocationGames.UnitRanking.max_circulation_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:26:05.462635+00:00
-- url     : https://prove2.me/submissions/c44895f8-e38c-45ce-b16a-2be75aacc603

import Mathlib
import Theorems.hex_cf.hex_22.Thm_FlowAllocationGames_UnitRanking_clearing_isFeasible_greatest
import Definitions.hex_3a.hex_bd.Def_FlowAllocationGames_UnitRanking_Game
import Definitions.hex_74.hex_07.Def_FlowAllocationGames_UnitRanking_Profile
import Definitions.hex_58.hex_0d.Def_FlowAllocationGames_UnitRanking_IsUnitRankingProfile
import Definitions.hex_95.hex_a5.Def_FlowAllocationGames_UnitRanking_totalFlow
import Definitions.hex_7d.hex_ce.Def_FlowAllocationGames_UnitRanking_Circ
import Definitions.hex_86.hex_db.Def_FlowAllocationGames_UnitRanking_circValue
import Definitions.hex_c6.hex_fa.Def_FlowAllocationGames_UnitRanking_IsMaxCirculation

namespace FlowAllocationGames.UnitRanking.UBAux

lemma sum_inFlow {n m : ℕ} (Γ : Game n m) (f : Fin m → ℕ) : ∑ v, inFlow Γ f v = ∑ e, f e := by
  unfold inFlow
  exact Finset.sum_fiberwise Finset.univ Γ.head f

lemma sum_outFlow {n m : ℕ} (Γ : Game n m) (f : Fin m → ℕ) : ∑ v, outFlow Γ f v = ∑ e, f e := by
  unfold outFlow
  exact Finset.sum_fiberwise Finset.univ Γ.tail f

lemma outFlow_feasible {n m : ℕ} (Γ : Game n m) (a : Profile m) (ha : IsUnitRankingProfile Γ a)
    (f : Fin m → ℕ) (hf : IsFeasible Γ a f) (v : Fin n) :
    outFlow Γ f v = min (cplus Γ v) (supply Γ f v) := by
  rw [← ha.2 v (supply Γ f v)]
  unfold outFlow
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  rw [hf e, he]

end FlowAllocationGames.UnitRanking.UBAux

open FlowAllocationGames.UnitRanking FlowAllocationGames.UnitRanking.UBAux

theorem solution {n m : ℕ} (Γ : Game n m) (x : Circ n m)
    (hx : IsMaxCirculation Γ x) :
    (∀ v, x.fromS v = Γ.b v) ∧
    circValue x = 2 * ∑ v, Γ.b v + ∑ e, x.flow e ∧
    ∀ a : Profile m, IsUnitRankingProfile Γ a → totalFlow Γ a ≤ ∑ e, x.flow e := by
  classical
  obtain ⟨⟨hcap, hfrom, hcons, hs⟩, hmax⟩ := hx
  have hsat : ∀ v, x.fromS v = Γ.b v := by
    intro v
    by_contra hne
    have hlt : x.fromS v < Γ.b v := lt_of_le_of_ne (hfrom v) hne
    let x' : Circ n m := ⟨x.flow, Function.update x.toS v (x.toS v + 1),
      Function.update x.fromS v (x.fromS v + 1)⟩
    have hc : IsCirculation Γ x' := by
      refine ⟨hcap, fun w => ?_, fun w => ?_, ?_⟩
      · by_cases hw : w = v
        · subst hw; simp [x']; omega
        · simp [x', hw, hfrom w]
      · by_cases hw : w = v
        · subst hw; simp only [x', Function.update_self]; have := hcons w; omega
        · simp only [x', Function.update_of_ne hw]; exact hcons w
      · simp only [x']
        rw [Finset.sum_update_of_mem (Finset.mem_univ v), Finset.sum_update_of_mem (Finset.mem_univ v)]
        have h1 := Finset.add_sum_erase Finset.univ x.toS (Finset.mem_univ v)
        have h2 := Finset.add_sum_erase Finset.univ x.fromS (Finset.mem_univ v)
        simp only [Finset.sdiff_singleton_eq_erase] at *
        omega
    have := hmax x' hc
    unfold circValue at this
    simp only [x'] at this
    rw [Finset.sum_update_of_mem (Finset.mem_univ v), Finset.sum_update_of_mem (Finset.mem_univ v)] at this
    have h1 := Finset.add_sum_erase Finset.univ x.toS (Finset.mem_univ v)
    have h2 := Finset.add_sum_erase Finset.univ x.fromS (Finset.mem_univ v)
    simp only [Finset.sdiff_singleton_eq_erase] at *
    omega
  have hsb : ∑ v, x.fromS v = ∑ v, Γ.b v := Finset.sum_congr rfl fun v _ => hsat v
  have hval : circValue x = 2 * ∑ v, Γ.b v + ∑ e, x.flow e := by
    unfold circValue; rw [hs, hsb]; ring
  refine ⟨hsat, hval, fun a ha => ?_⟩
  obtain ⟨hfeas, -⟩ := clearing_isFeasible_greatest Γ a ha.1
  set f := clearing Γ a
  have hle : ∀ v, outFlow Γ f v ≤ supply Γ f v := fun v => by
    rw [outFlow_feasible Γ a ha f hfeas v]; exact min_le_right _ _
  let y : Circ n m := ⟨f, fun v => supply Γ f v - outFlow Γ f v, Γ.b⟩
  have hsumTo : ∑ v, (supply Γ f v - outFlow Γ f v) = ∑ v, Γ.b v := by
    have h1 : ∑ v, (supply Γ f v - outFlow Γ f v) + ∑ v, outFlow Γ f v = ∑ v, supply Γ f v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)
    have h2 : ∑ v, supply Γ f v = ∑ v, Γ.b v + ∑ v, inFlow Γ f v := by
      unfold supply; rw [Finset.sum_add_distrib]
    rw [sum_outFlow] at h1; rw [sum_inFlow] at h2
    omega
  have hyc : IsCirculation Γ y := by
    refine ⟨fun e => ?_, fun v => le_rfl, fun v => ?_, ?_⟩
    · show f e ≤ Γ.c e
      rw [hfeas e]; exact ha.1.1 e _
    · show Γ.b v + inFlow Γ f v = outFlow Γ f v + (supply Γ f v - outFlow Γ f v)
      have := hle v; unfold supply at *; omega
    · exact hsumTo
  have h3 := hmax y hyc
  have h4 : circValue y = ∑ e, f e + ∑ v, Γ.b v + ∑ v, Γ.b v := by
    unfold circValue
    show ∑ e, f e + ∑ v, (supply Γ f v - outFlow Γ f v) + ∑ v, Γ.b v = _
    rw [hsumTo]
  rw [h4, hval] at h3
  show ∑ e, f e ≤ _
  omega
