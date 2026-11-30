-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_minimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:35:06.549321+00:00
-- url     : https://prove2.me/submissions/03786103-1ff7-425b-8799-d7017127e394
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

import Theorems.hex_26.hex_25.Thm_SPGT_S58_lemma_6_1_antipath
import Theorems.hex_f1.hex_b5.Thm_SPGT_S58_lemma_6_1_odd
import Theorems.hex_af.hex_63.Thm_SPGT_S58_lemma_6_1_even

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT


theorem S58e_chain_of_induced {V : Type*} (H : SimpleGraph V) (P : List V)
    (hP : IsInducedPath H P) : P.IsChain H.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have := (hP.2.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩).2 (Or.inl rfl)
  simpa using this

theorem S58e_reach_of_chain {V : Type*} (H : SimpleGraph V) (S : Set V) :
    ∀ (P : List V), P.IsChain H.Adj → ∀ (hS : ∀ x ∈ P, x ∈ S),
      ∀ a (ha : a ∈ P) b (hb : b ∈ P), (H.induce S).Reachable ⟨a, hS a ha⟩ ⟨b, hS b hb⟩
  | [], _, _, a, ha, _, _ => by simp at ha
  | [x], _, hS, a, ha, b, hb => by
    simp at ha hb; subst ha; subst hb; rfl
  | x :: y :: t, hc, hS, a, ha, b, hb => by
    rw [List.isChain_cons_cons] at hc
    have ih := S58e_reach_of_chain H S (y :: t) hc.2 (fun z hz => hS z (List.mem_cons_of_mem _ hz))
    have hxy : (H.induce S).Reachable ⟨x, hS x (by simp)⟩ ⟨y, hS y (by simp)⟩ :=
      SimpleGraph.Adj.reachable (by simpa using hc.1)
    have key : ∀ c (hc' : c ∈ x :: y :: t), (H.induce S).Reachable ⟨x, hS x (by simp)⟩ ⟨c, hS c hc'⟩ := by
      intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc''
      · rfl
      · exact hxy.trans (ih y (by simp) c hc'')
    exact (key a ha).symm.trans (key b hb)

theorem S58e_conn_of_chain {V : Type*} (H : SimpleGraph V) (P : List V) (hc : P.IsChain H.Adj) :
    IsConnectedSet H {y | y ∈ P} := by
  intro u hu v hv
  exact S58e_reach_of_chain H {y | y ∈ P} P hc (fun x hx => hx) u hu v hv

open SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hmin : ∀ Z : Set V, Z ⊆ Y → Z ≠ Y → IsConnectedSet Gᶜ Z →
      Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Z}) :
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
  obtain ⟨Q, hQ, hQ2, hQY⟩ := SPGT.S58.lemma_6_1_antipath G J R hR Y hY hYm hX hmin
  have hch := S58e_chain_of_induced Gᶜ Q hQ
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
  have hnd := hQ.2.1
  have hsub1 : {y | y ∈ (a :: t).tail} ⊆ Y := fun y hy => (hQY y).2 (List.mem_cons_of_mem _ hy)
  have hne1 : {y | y ∈ (a :: t).tail} ≠ Y := by
    intro h
    have : a ∈ {y | y ∈ (a :: t).tail} := h ▸ (hQY a).2 (by simp)
    exact (List.nodup_cons.1 hnd).1 this
  have hS1 := hmin _ hsub1 hne1 (S58e_conn_of_chain Gᶜ _ (hch.tail))
  have hdl : (a :: t).dropLast ++ [(a :: t).getLast (by simp)] = a :: t := List.dropLast_append_getLast _
  have hsub2 : {y | y ∈ (a :: t).dropLast} ⊆ Y := fun y hy => (hQY y).2 (List.mem_of_mem_dropLast hy)
  have hne2 : {y | y ∈ (a :: t).dropLast} ≠ Y := by
    intro h
    have hl : (a :: t).getLast (by simp) ∈ {y | y ∈ (a :: t).dropLast} :=
      h ▸ (hQY _).2 (List.getLast_mem _)
    have hnd' := hnd
    rw [← hdl, List.nodup_append] at hnd'
    exact hnd'.2.2 _ hl _ (by simp) rfl
  have hch2 : ((a :: t).dropLast).IsChain Gᶜ.Adj := by
    have := hch
    rw [← hdl] at this
    exact this.left_of_append
  have hS2 := hmin _ hsub2 hne2 (S58e_conn_of_chain Gᶜ _ hch2)
  rcases Nat.even_or_odd ((a :: t).length - 1) with he | ho
  · exact SPGT.S58.lemma_6_1_even G hG J hJ R hR Y (a :: t) hQ hQ2 hQY hYm hX hS1 hS2 he
  · exact SPGT.S58.lemma_6_1_odd G hG J hJ R hR Y (a :: t) hQ hQ2 hQY hYm hX hS1 hS2 ho
