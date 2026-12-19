-- Prove2me | solution 1 for InterdepComplexity.lp_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:25:45.740675+00:00
-- url     : https://prove2.me/submissions/db3fcfd2-977b-4e0b-acd2-57d972ebb4f5

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Theorems.hex_79.hex_2c.Thm_InterdepComplexity_conflict_pair_formulas

namespace InterdepComplexity.LPProof
open InterdepComplexity

theorem mono_prec {k : ℕ} {σ : SignalOrders 2 k} {x : AllocRule 2 k}
    (hx : x ∈ truthfulPolytope σ) {a b : Profile 2 k} (h : Relation.TransGen (arc σ) a b) :
    x 0 a ≤ x 0 b := by
  obtain ⟨-, hsum, hmon⟩ := hx
  have harc : ∀ a b, arc σ a b → x 0 a ≤ x 0 b := by
    intro a b hab
    rcases hab with ⟨r, t, t', h, rfl, rfl⟩ | ⟨r, t, t', h, rfl, rfl⟩
    · exact hmon 0 r t t' h
    · have h1 := hmon 1 r t t' h
      have s1 := hsum (join 1 t r)
      have s2 := hsum (join 1 t' r)
      rw [Fin.sum_univ_two] at s1 s2
      linarith
  induction h with
  | single hab => exact harc _ _ hab
  | tail _ hbc ih => exact ih.trans (harc _ _ hbc)

/-- The rule `(x₁, 1 − x₁)` of a feasible point of (4). -/
def lift {k : ℕ} (x₁ : Profile 2 k → ℝ) : AllocRule 2 k := fun i s => if i = 0 then x₁ s else 1 - x₁ s

theorem lift_mem {k : ℕ} (σ : SignalOrders 2 k) (x₁ : Profile 2 k → ℝ)
    (h01 : ∀ s, 0 ≤ x₁ s ∧ x₁ s ≤ 1) (hm : ∀ a b, Prec σ a b → x₁ a ≤ x₁ b) :
    lift x₁ ∈ truthfulPolytope σ := by
  have harc : ∀ a b, arc σ a b → x₁ a ≤ x₁ b := by
    intro a b hab
    by_cases h : a = b
    · rw [h]
    · exact hm a b ⟨Relation.TransGen.single hab, h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i s; fin_cases i
    · simp [lift]; exact (h01 s).1
    · simp [lift]; exact (h01 s).2
  · intro s; simp [lift, Fin.sum_univ_two]
  · intro i r t t' h
    fin_cases i
    · simp only [lift, Fin.zero_eta, ↓reduceIte]
      exact harc _ _ (Or.inl ⟨r, t, t', h, rfl, rfl⟩)
    · simp only [lift, Fin.mk_one, one_ne_zero, ↓reduceIte, sub_le_sub_iff_left]
      exact harc _ _ (Or.inr ⟨r, t, t', h, rfl, rfl⟩)

theorem inner_eq {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (x : AllocRule 2 k) (s : Profile 2 k)
    (hsum : x 0 s + x 1 s = 1) :
    ∑ i, x i s * ρ i s = x 0 s * ρ 0 s + (1 - x 0 s) * ρ 1 s := by
  rw [Fin.sum_univ_two]
  have : x 1 s = 1 - x 0 s := by linarith
  rw [this]

theorem inner_pos {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (hρ : IsRatioCollection ρ)
    (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (s : Profile 2 k) :
    0 < y * ρ 0 s + (1 - y) * ρ 1 s := by
  have a := (hρ.1 0 s).1; have b := (hρ.1 1 s).1
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]; simp; exact a
  · nlinarith

theorem lp45 {k : ℕ} (hk : 0 < k) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : IsRatioCollection ρ) (σ : SignalOrders 2 k) :
    IsGreatest {β : ℝ | ∃ x₁ : Profile 2 k → ℝ, (∀ s, 0 ≤ x₁ s ∧ x₁ s ≤ 1) ∧
        (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) ∧
        (∀ a b, Prec σ a b → x₁ a ≤ x₁ b)} (1 / optV ρ σ) ∧
    IsGreatest {β : ℝ | ∃ x₁ : Profile 2 k → ℝ, (∀ s, x₁ s = 0 ∨ x₁ s = 1) ∧
        (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) ∧
        (∀ a b, Prec σ a b → x₁ a ≤ x₁ b)} (1 / optD ρ σ) := by
  obtain ⟨hV, -, hD⟩ := conflict_pair_formulas hk ρ hρ σ
  have hne : Nonempty (Profile 2 k) := ⟨fun _ => ⟨0, hk⟩⟩
  -- general facts on a truthful rule
  have hT : ∀ x ∈ truthfulPolytope σ, ∀ s, 0 ≤ x 0 s ∧ x 0 s ≤ 1 ∧ x 0 s + x 1 s = 1 := by
    intro x hx s
    obtain ⟨hnn, hsum, -⟩ := hx
    have := hsum s; rw [Fin.sum_univ_two] at this
    exact ⟨hnn 0 s, by linarith [hnn 1 s], this⟩
  -- the bound of one term by the maximum
  have hterm : ∀ x : AllocRule 2 k, ∀ s, 1 / ∑ i, x i s * ρ i s ≤ ratioV ρ x := fun x s =>
    le_ciSup (Set.finite_range (fun s => 1 / ∑ i, x i s * ρ i s)).bddAbove s
  -- a ratio of a truthful rule is at least `1`
  have hge1 : ∀ x ∈ truthfulPolytope σ, 1 ≤ ratioV ρ x := by
    intro x hx
    obtain ⟨s⟩ := hne
    obtain ⟨a0, a1, asum⟩ := hT x hx s
    refine le_trans ?_ (hterm x s)
    rw [inner_eq ρ x s asum]
    have hp := inner_pos ρ hρ (x 0 s) a0 a1 s
    rw [le_div_iff₀ hp, one_mul]
    have := (hρ.1 0 s).2; have := (hρ.1 1 s).2
    nlinarith
  have hinner : ∀ (x₁ : Profile 2 k → ℝ) s,
      ∑ i, lift x₁ i s * ρ i s = x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s := by
    intro x₁ s; simp [lift, Fin.sum_univ_two]
  -- upper bound on a feasible point
  have hup : ∀ (F : ℝ) (x₁ : Profile 2 k → ℝ) (β : ℝ), 0 < F →
      (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) → F ≤ ratioV ρ (lift x₁) → β ≤ 1 / F := by
    intro F x₁ β hF hb hle
    by_cases hβ : β ≤ 0
    · exact hβ.trans (by positivity)
    · push Not at hβ
      have : ratioV ρ (lift x₁) ≤ 1 / β := by
        unfold ratioV
        refine Real.iSup_le (fun s => ?_) (by positivity)
        rw [hinner]
        exact one_div_le_one_div_of_le hβ (hb s)
      exact (le_one_div hβ hF).2 (hle.trans this)
  -- the optimum point
  have hopt : ∀ x ∈ truthfulPolytope σ, ∀ F, ratioV ρ x = F →
      ∀ s, x 0 s * ρ 0 s + (1 - x 0 s) * ρ 1 s ≥ 1 / F := by
    intro x hx F hxF s
    obtain ⟨a0, a1, asum⟩ := hT x hx s
    have h1 := hterm x s
    rw [hxF, inner_eq ρ x s asum] at h1
    have hp := inner_pos ρ hρ (x 0 s) a0 a1 s
    have hF : 0 < F := by rw [← hxF]; exact lt_of_lt_of_le one_pos (hge1 x hx)
    rw [div_le_iff₀ hp] at h1
    rw [ge_iff_le, div_le_iff₀ hF]
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hxF⟩ := hV.1
    have he : optV ρ σ = formulaV ρ σ := hV.csInf_eq
    rw [he]
    exact ⟨x 0, fun s => ⟨(hT x hx s).1, (hT x hx s).2.1⟩, hopt x hx _ hxF,
      fun a b h => mono_prec hx h.1⟩
  · rintro β ⟨x₁, h01, hb, hm⟩
    obtain ⟨x, hx, hxF⟩ := hV.1
    have he : optV ρ σ = formulaV ρ σ := hV.csInf_eq
    have hF : 0 < formulaV ρ σ := by rw [← hxF]; exact lt_of_lt_of_le one_pos (hge1 x hx)
    rw [he]
    exact hup _ x₁ β hF hb (hV.2 ⟨lift x₁, lift_mem σ x₁ h01 hm, rfl⟩)
  · obtain ⟨x, hx, hxF⟩ := hD.1
    have he : optD ρ σ = formulaD ρ σ := hD.csInf_eq
    rw [he]
    exact ⟨x 0, fun s => hx.2 0 s, hopt x hx.1 _ hxF, fun a b h => mono_prec hx.1 h.1⟩
  · rintro β ⟨x₁, h01, hb, hm⟩
    obtain ⟨x, hx, hxF⟩ := hD.1
    have he : optD ρ σ = formulaD ρ σ := hD.csInf_eq
    have hF : 0 < formulaD ρ σ := by rw [← hxF]; exact lt_of_lt_of_le one_pos (hge1 x hx.1)
    rw [he]
    have h01' : ∀ s, 0 ≤ x₁ s ∧ x₁ s ≤ 1 := fun s => by
      rcases h01 s with h | h <;> rw [h] <;> norm_num
    have hmem : lift x₁ ∈ detTruthful σ := by
      refine ⟨lift_mem σ x₁ h01' hm, fun i s => ?_⟩
      fin_cases i
      · simp only [lift, Fin.zero_eta, ↓reduceIte]; exact h01 s
      · simp only [lift, Fin.mk_one, one_ne_zero, ↓reduceIte]
        rcases h01 s with h | h <;> rw [h] <;> norm_num
    exact hup _ x₁ β hF hb (hD.2 ⟨lift x₁, hmem, rfl⟩)

end InterdepComplexity.LPProof

open InterdepComplexity in
theorem solution {k : ℕ} (hk : 0 < k) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : IsRatioCollection ρ) (σ : SignalOrders 2 k) :
    IsGreatest {β : ℝ | ∃ x₁ : Profile 2 k → ℝ, (∀ s, 0 ≤ x₁ s ∧ x₁ s ≤ 1) ∧
        (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) ∧
        (∀ a b, Prec σ a b → x₁ a ≤ x₁ b)} (1 / optV ρ σ) ∧
    IsGreatest {β : ℝ | ∃ x₁ : Profile 2 k → ℝ, (∀ s, x₁ s = 0 ∨ x₁ s = 1) ∧
        (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) ∧
        (∀ a b, Prec σ a b → x₁ a ≤ x₁ b)} (1 / optD ρ σ) :=
  InterdepComplexity.LPProof.lp45 hk ρ hρ σ
