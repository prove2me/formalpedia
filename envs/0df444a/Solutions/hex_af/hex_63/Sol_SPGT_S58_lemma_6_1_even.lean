-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_even
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:08:23.963241+00:00
-- url     : https://prove2.me/submissions/ef791c0a-7231-484a-857f-0c6dc14ba775
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_23.hex_88.Thm_SPGT_S58_lemma_6_1_even_claim8
import Theorems.hex_0d.hex_63.Thm_SPGT_S58_lemma_6_1_even_claim9
import Theorems.hex_74.hex_ec.Thm_SPGT_S58_lemma_6_1_even_core
import Theorems.hex_e3.hex_e8.Thm_SPGT_S58_lemma_6_1_compl_K4
import Theorems.hex_ac.hex_2f.Thm_SPGT_S58_lemma_6_1_claim1

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem S61e_major_overshadow {W V : Type*} [Fintype V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (y : V) (hy : IsMajor J G (appS R) (appN J R) y) (c : W) :
    {x | x ∈ appN J R c ∧ ¬ G.Adj y x}.ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff_subsingleton]
  rintro x ⟨⟨v, hcv, hxv⟩, hnx⟩ x' ⟨⟨v', hcv', hxv'⟩, hnx'⟩
  have hsat := hy.2 c v v' hcv hcv'
  have hxm : x ∈ appS R c v := List.mem_of_head? hxv
  have hxm' : x' ∈ appS R c v' := List.mem_of_head? hxv'
  have : v = v' := hsat (fun h => hnx (h ⟨⟨v, hcv, hxv⟩, hxm⟩))
    (fun h => hnx' (h ⟨⟨v', hcv', hxv'⟩, hxm'⟩))
  subst this
  rw [hxv] at hxv'
  exact Option.some_inj.mp hxv'

theorem S61e_notin_Q {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (Y : Set V) (Q : List V) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q)
    (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y) (x : V) (hx : x ∈ appVerts J R) : x ∉ Q := by
  intro hxQ
  exact (hYm x ((hQY x).2 hxQ)).1 hx

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1)) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧ (EnlargementAppears J G ∨ EnlargementAppears J Gᶜ)) ∨
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧ AppearsK4Nondegenerate Gᶜ) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed p q r s : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (R w₂ w₄).head? = some p ∧ (R w₃ w₁).head? = some q ∧
        (R w₄ w₂).head? = some r ∧ (R w₁ w₃).head? = some s ∧
        ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ¬ G.Adj y y' ∧
          G.Adj y ea ∧ G.Adj y eb ∧ G.Adj y ed ∧ G.Adj y q ∧ G.Adj y r ∧
          (∀ x ∈ appVerts J R, G.Adj y x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = q ∨ x = r) ∧
          G.Adj y' eb ∧ G.Adj y' ec ∧ G.Adj y' ed ∧ G.Adj y' p ∧ G.Adj y' s ∧
          (∀ x ∈ appVerts J R, G.Adj y' x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = p ∨ x = s)) := by
  classical
  have hlen3 : 3 ≤ Q.length := by
    obtain ⟨k, hk⟩ := heven
    rcases Nat.even_or_odd' (Q.length - 1) with ⟨m, hm⟩ | ⟨m, hm⟩ <;> omega
  have hodd : Odd Q.length := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  have h8 : ∀ h₁ ∈ appVerts J R, ∀ h₂ ∈ appVerts J R, IsCompleteTo G h₁ {y | y ∈ Q.tail} →
      ¬ IsCompleteTo G h₁ Y → IsCompleteTo G h₂ {y | y ∈ Q.dropLast} → ¬ IsCompleteTo G h₂ Y →
      G.Adj h₁ h₂ := by
    intro h₁ _ h₂ _ hc₁ hn₁ hc₂ hn₂
    refine SPGT.S58.lemma_6_1_even_claim8 G hG Q hQ hlen3 heven h₁ h₂ (fun y hy => hc₁ y hy) ?_
      (fun y hy => hc₂ y hy) ?_
    · by_contra hcon
      push Not at hcon
      exact hn₁ (fun y hy => hcon y ((hQY y).1 hy))
    · by_contra hcon
      push Not at hcon
      exact hn₂ (fun y hy => hcon y ((hQY y).1 hy))
  have h9 := fun Z hZ P hP hPa hP4 hPe hhd hlt hint f hf hfZ =>
    SPGT.S58.lemma_6_1_even_claim9 G hG J hJ R hR Y Q hQ hQ2 hQY hYm hS1 hS2 heven Z hZ P hP hPa hP4
      hPe hhd hlt hint f hf hfZ
  have hcore := SPGT.S58.lemma_6_1_even_core G hG J hJ R hR Y Q hQ hQ2 hQY hYm hX hS1 hS2 heven h8 h9
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
  have hyY : a ∈ Y := (hQY a).2 (by simp)
  rcases hcore with ⟨hJt, c₁, c₂, hc, hco, hc3⟩ | ⟨hJt, hdeg, e₁, d₂, e₂, d₁, f₁, f₂, e₃, hmem, hX1, hX2, hXX, hne, hadj, hnon⟩ | hD | ⟨hK4, w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, ea, eb, ec, ed, hra, hrb, hrc, hrd, hXC, hX3⟩
  · refine Or.inl ⟨hJt, R, hR, c₁, c₂, hc, hco, hc3, a, ?_, ?_⟩
    · exact S61e_major_overshadow J G R a (hYm a hyY) c₁
    · exact S61e_major_overshadow J G R a (hYm a hyY) c₂
  · refine Or.inr (Or.inr (Or.inl ⟨hJt, hdeg, ?_⟩))
    have hnQ : ∀ x ∈ appVerts J R, x ∉ a :: t := S61e_notin_Q J G R Y (a :: t) hQY hYm
    have hlast : ((a :: t).dropLast ++ [(a :: t).getLast (by simp)]) = a :: t :=
      List.dropLast_append_getLast _
    refine SPGT.S58.lemma_6_1_compl_K4 G (a :: t) hQ hlen3 hodd e₁ d₂ e₂ d₁ f₁ f₂ e₃ ?_ ?_ ?_ hne hadj hnon
    · intro x hx
      obtain ⟨hc, hn⟩ := hX1 x hx
      refine ⟨hnQ x (hmem x (by simp at hx ⊢; tauto)), fun y hy => hc y hy, ?_⟩
      intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hy
      subst hy
      intro hya
      apply hn
      intro z hz
      rcases List.mem_cons.1 ((hQY z).1 hz) with rfl | hzt
      · exact hya
      · exact hc z hzt
    · intro x hx
      obtain ⟨hc, hn⟩ := hX2 x hx
      refine ⟨hnQ x (hmem x (by simp at hx ⊢; tauto)), fun y hy => hc y hy, ?_⟩
      intro y hy
      intro hya
      apply hn
      intro z hz
      have hzQ := (hQY z).1 hz
      rw [← hlast] at hzQ
      rcases List.mem_append.1 hzQ with hzd | hzl
      · exact hc z hzd
      · rw [List.mem_singleton] at hzl
        rw [List.getLast?_eq_some_getLast (by simp), Option.mem_def, Option.some_inj] at hy
        rw [hzl, hy]; exact hya
    · intro x hx
      refine ⟨hnQ x (hmem x (by simp at hx ⊢; tauto)), fun y hy => hXX x hx y ((hQY y).2 hy)⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
  · exact SPGT.S58.lemma_6_1_claim1 G hG J hJ R hR Y (a :: t) hQ hQ2 hQY hYm hX hS1 hS2 hK4 w₁ w₂ w₃ w₄
      ⟨h12, h13, h14, h23, h24, h34⟩ ea eb ec ed hra hrb hrc hrd hXC hX3
