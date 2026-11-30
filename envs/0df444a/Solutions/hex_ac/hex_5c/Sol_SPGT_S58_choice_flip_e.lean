-- Prove2me | solution 1 for SPGT.S58.choice_flip_e
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:56:27.658431+00:00
-- url     : https://prove2.me/submissions/d022f044-e33c-4b12-a0f7-1074ec7840c6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (S : W → W → Set V) (N : W → Set V) (Q : (W → W → List V) → Prop)
    (R R' : W → W → List V) (hR : IsChoiceOfRungs J G S N R) (hR' : IsChoiceOfRungs J G S N R')
    (hE : ∃ a b, J.Adj a b) (hQ : Q R) (hQ' : ¬ Q R') :
    ∃ R₁ R₂ : W → W → List V, IsChoiceOfRungs J G S N R₁ ∧ IsChoiceOfRungs J G S N R₂ ∧
      Q R₁ ∧ ¬ Q R₂ ∧ ∃ a b, J.Adj a b ∧ ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v := by
  classical
  let D : (W → W → List V) → Finset (W × W) := fun R₀ =>
    Finset.univ.filter (fun p : W × W => J.Adj p.1 p.2 ∧ R₀ p.1 p.2 ≠ R' p.1 p.2)
  have key : ∀ n : ℕ, ∀ R₀ : W → W → List V, IsChoiceOfRungs J G S N R₀ → Q R₀ → (D R₀).card ≤ n →
      ∃ R₁ R₂ : W → W → List V, IsChoiceOfRungs J G S N R₁ ∧ IsChoiceOfRungs J G S N R₂ ∧
        Q R₁ ∧ ¬ Q R₂ ∧ ∃ a b, J.Adj a b ∧ ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v := by
    intro n
    induction n with
    | zero =>
      intro R₀ h0 hq hc
      obtain ⟨a, b, hab⟩ := hE
      refine ⟨R₀, R', h0, hR', hq, hQ', a, b, hab, fun u v huv _ => ?_⟩
      by_contra hne
      have : (u, v) ∈ D R₀ := by simp [D, huv, hne]
      have := Finset.card_pos.mpr ⟨_, this⟩
      omega
    | succ n ih =>
      intro R₀ h0 hq hc
      by_cases hex : ∃ a b, J.Adj a b ∧ R₀ a b ≠ R' a b
      · obtain ⟨a, b, hab, hne⟩ := hex
        let R₁ : W → W → List V := fun u v => if s(u, v) = s(a, b) then R' u v else R₀ u v
        have h1 : IsChoiceOfRungs J G S N R₁ := by
          intro u v huv
          by_cases he : s(u, v) = s(a, b)
          · have he' : s(v, u) = s(a, b) := by rw [Sym2.eq_swap]; exact he
            simp only [R₁, he, he', if_true]
            exact hR' u v huv
          · have he' : ¬ s(v, u) = s(a, b) := by rw [Sym2.eq_swap]; exact he
            simp only [R₁, he, he', if_false]
            exact h0 u v huv
        have hsub : D R₁ ⊂ D R₀ := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(a, b), ?_, ?_⟩
            · simp [D, hab, hne]
            · simp [D, R₁]
          · intro p hp
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            refine ⟨hp.1, ?_⟩
            have h2 := hp.2
            by_cases he : s(p.1, p.2) = s(a, b)
            · exfalso; apply h2; show (if s(p.1, p.2) = s(a, b) then R' p.1 p.2 else R₀ p.1 p.2) = R' p.1 p.2
              rw [if_pos he]
            · have e : R₁ p.1 p.2 = R₀ p.1 p.2 := by
                show (if s(p.1, p.2) = s(a, b) then R' p.1 p.2 else R₀ p.1 p.2) = _
                rw [if_neg he]
              rwa [e] at h2
        have hlt := Finset.card_lt_card hsub
        by_cases hq1 : Q R₁
        · exact ih R₁ h1 hq1 (by omega)
        · refine ⟨R₀, R₁, h0, h1, hq, hq1, a, b, hab, fun u v _ he => ?_⟩
          show R₀ u v = (if s(u, v) = s(a, b) then R' u v else R₀ u v)
          rw [if_neg he]
      · push Not at hex
        obtain ⟨a, b, hab⟩ := hE
        exact ⟨R₀, R', h0, hR', hq, hQ', a, b, hab, fun u v huv _ => hex u v huv⟩
  exact key _ R hR hQ le_rfl
