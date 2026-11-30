-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_even_core_c
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:58.165714+00:00
-- url     : https://prove2.me/submissions/7f8d2630-79ad-4aeb-8c46-327d4e7b0361

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Theorems.hex_97.hex_c9.Thm_SPGT_S58_lemma_6_1_c11
import Theorems.hex_65.hex_e8.Thm_SPGT_S58_lemma_6_1_c12
import Theorems.hex_ac.hex_8f.Thm_SPGT_S58_lemma_6_1_c13

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1))
    (h8 : ∀ h₁ ∈ appVerts J R, ∀ h₂ ∈ appVerts J R, IsCompleteTo G h₁ {y | y ∈ Q.tail} →
      ¬ IsCompleteTo G h₁ Y → IsCompleteTo G h₂ {y | y ∈ Q.dropLast} → ¬ IsCompleteTo G h₂ Y →
      G.Adj h₁ h₂)
    (h9 : ∀ Z : Set V, (Z = Y ∨ Z = {y | y ∈ Q.tail} ∨ Z = {y | y ∈ Q.dropLast}) →
      ∀ P : List V, IsInducedPath G P → (∀ x ∈ P, x ∈ appVerts J R) → 4 ≤ P.length →
      Even P.length → (∀ x ∈ P.head?, IsCompleteTo G x Z) → (∀ x ∈ P.getLast?, IsCompleteTo G x Z) →
      (∀ x ∈ P.tail.dropLast, ¬ IsCompleteTo G x Z) →
      ∀ f ∈ appVerts J R, IsCompleteTo G f Z →
        (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x)) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧
      ∃ c₁ c₂, J.Adj c₁ c₂ ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ e₁ d₂ e₂ d₁ f₁ f₂ e₃ g : V,
        (∀ x ∈ [e₁, d₂], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y) ∧
        (∀ x ∈ [e₂, d₁], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y) ∧
        (∀ x ∈ [f₁, f₂, e₃], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y) ∧
        (e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃) ∧
        (G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
          G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃) ∧
        (¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
          ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃) ∧
        (∀ x ∈ [e₁, d₂, e₂, d₁], g ≠ x ∧ ¬ G.Adj g x)) ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧
      ∃ ε : Fin 3 → Fin 3 → V, (∀ i j k l, ε i j = ε k l → i = k ∧ j = l) ∧
        (∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l)) ∧
        (∀ x ∈ [ε 0 0, ε 1 1], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y) ∧
        (∀ x ∈ [ε 0 1, ε 1 0], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y) ∧
        (∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y)) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (∀ x ∈ appVerts J R, IsCompleteTo G x Y → x = ea ∨ x = eb ∨ x = ec ∨ x = ed) ∧
        ¬ (IsCompleteTo G ea Y ∧ IsCompleteTo G eb Y ∧ IsCompleteTo G ec Y ∧ IsCompleteTo G ed Y)) := by
  have hS : SPGT.S61f.CoreSetting G J R Y Q :=
    ⟨hG, hJ, hR, hQ, hQ2, hQY, hYm, hX, hS1, hS2, heven, h8, h9⟩
  have key : SPGT.S61f.CoreOut G J R Y Q := by
    rcases SPGT.S58.lemma_6_1_c11 G J R Y Q hS with h | ⟨b, v₁, v₂, v₃, hb, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
    · exact h
    · by_cases hn₁ : J.Adj v₁ v₂ ∧ R v₁ v₂ = [f₁]
      · obtain ⟨hs, -⟩ := hb
        exact SPGT.S58.lemma_6_1_c13 G J R Y Q hS b v₁ v₂ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.2.1
          hs.2.2.2.2.2.2.2 hn₁.1 f₁ hn₁.2 hf₁.2.1
      by_cases hn₂ : J.Adj v₁ v₂ ∧ R v₁ v₂ = [f₂]
      · obtain ⟨hs, -⟩ := hb
        exact SPGT.S58.lemma_6_1_c13 G J R Y Q hS b v₁ v₂ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.2.1
          hs.2.2.2.2.2.2.2 hn₂.1 f₂ hn₂.2 hf₂.2.1
      exact SPGT.S58.lemma_6_1_c12 G J R Y Q hS b v₁ v₂ v₃ hb f₁ f₂ hf₁ hf₂ hn₁ hn₂
  exact key
