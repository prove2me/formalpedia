-- Prove2me | solution 1 for MinimaxSLP.ObjExtremal.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-11-05T22:39:15.20721+00:00
-- url     : https://prove2.me/submissions/d8e6647a-d445-495d-89ab-30f9bd262a76

import Mathlib
import Definitions.hex_ea.hex_5e.Def_MomentDRO_Conf_Setting
import Definitions.hex_00.hex_96.Def_MinimaxSLP_ObjExtremal_Model
import Theorems.hex_5e.hex_d5.Thm_MinimaxSLP_ObjExtremal_strong_duality
import Theorems.hex_0f.hex_a8.Thm_MinimaxSLP_ObjExtremal_lemma_2_1
import Theorems.hex_5a.hex_56.Thm_MinimaxSLP_ObjExtremal_feasible9_approx

open MeasureTheory Matrix Filter Topology
open MinimaxSLP.ObjExtremal

theorem solution {m₁ n r d K : ℕ} [NeZero K]
    (A : Matrix (Fin m₁) (Fin n) ℝ) (b : Fin m₁ → ℝ)
    (W : Matrix (Fin r) (Fin d) ℝ) (T : Matrix (Fin r) (Fin n) ℝ) (h : Fin r → ℝ)
    (α β : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (μ : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.IsSymm) (hA4 : (Q - Matrix.vecMulVec μ μ).PosDef)
    (hA3 : ∀ q : Fin d → ℝ, ∃ π : Fin r → ℝ, Wᵀ *ᵥ π ≤ q)
    (x : Fin n → ℝ) (hx : x ∈ MinimaxSLP.ObjSDP.X A b) (hrec : (MinimaxSLP.ObjSDP.recourseSet W T h x).Nonempty) :
    (∃ P : ℕ → Measure (Fin d → ℝ), (∀ j, P j ∈ MinimaxSLP.ObjSDP.momentClass μ Q) ∧
      Tendsto (fun j => ∫ q, MinimaxSLP.ObjSDP.disutility α β (MinimaxSLP.ObjSDP.Qval W T h q x) ∂(P j)) atTop
        (𝓝 (MinimaxSLP.ObjSDP.Zx W T h α β μ Q x))) ∧
    IsLUB (MinimaxSLP.ObjSDP.primalValues W T h α β μ Q x) (MinimaxSLP.ObjSDP.Zx W T h α β μ Q x) ∧
    IsGLB (MinimaxSLP.ObjSDP.dualValues6 W T h α β μ Q x) (MinimaxSLP.ObjSDP.ZD W T h α β μ Q x) ∧
    IsLUB (dualValues9 W T h α β μ Q x) (ZDD W T h α β μ Q x) ∧
    MinimaxSLP.ObjSDP.Zx W T h α β μ Q x = MinimaxSLP.ObjSDP.ZD W T h α β μ Q x ∧
    MinimaxSLP.ObjSDP.ZD W T h α β μ Q x = ZDD W T h α β μ Q x := by
  obtain ⟨hlub, hglb, hZD⟩ := strong_duality A b W T h α β hα μ Q hQ hA4 hA3 x hx hrec
  have hL21 := (lemma_2_1 A b W T h α β hα μ Q hQ hA4 hA3 x hx hrec).1
  have hne : (MinimaxSLP.ObjSDP.primalValues W T h α β μ Q x).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hlub
    have := hlub.2 (show MinimaxSLP.ObjSDP.Zx W T h α β μ Q x - 1 ∈ upperBounds (∅ : Set ℝ) by
      simp)
    linarith
  -- (1) a maximizing sequence of distributions
  obtain ⟨u, -, -, hu_tend, hu_mem⟩ := hlub.exists_seq_monotone_tendsto hne
  choose P hP hPu using hu_mem
  -- (9) has least upper bound `Z(x)`
  have hub9 : MinimaxSLP.ObjSDP.Zx W T h α β μ Q x ∈ upperBounds (dualValues9 W T h α β μ Q x) := by
    rintro _ ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨P', hP', -, hb⟩ := feasible9_approx W T h α β hα μ Q hA3 x hrec s hs δ hδ
    have := hlub.1 ⟨P', hP', rfl⟩
    linarith
  have hlub9 : IsLUB (dualValues9 W T h α β μ Q x) (MinimaxSLP.ObjSDP.Zx W T h α β μ Q x) := by
    refine ⟨hub9, fun v hv => hlub.2 ?_⟩
    rintro _ ⟨P', hP', rfl⟩
    obtain ⟨-, s, hs, he⟩ := hL21 P' hP'
    have := hv ⟨s, hs, rfl⟩
    simp only at this ⊢
    linarith
  have hne9 : (dualValues9 W T h α β μ Q x).Nonempty := by
    obtain ⟨_, P', hP', rfl⟩ := hne
    obtain ⟨-, s, hs, -⟩ := hL21 P' hP'
    exact ⟨_, s, hs, rfl⟩
  have hZDD : ZDD W T h α β μ Q x = MinimaxSLP.ObjSDP.Zx W T h α β μ Q x := hlub9.csSup_eq hne9
  refine ⟨⟨P, hP, hu_tend.congr fun j => (hPu j).symm⟩, hlub, hglb, hZDD ▸ hlub9, hZD, ?_⟩
  rw [hZDD, hZD]
