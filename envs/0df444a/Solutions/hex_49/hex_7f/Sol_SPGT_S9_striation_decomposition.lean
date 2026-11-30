-- Prove2me | solution 1 for SPGT.S9.striation_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:08.905483+00:00
-- url     : https://prove2.me/submissions/8ec2de9e-bc61-4b92-90b7-0c90a7846c85

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation


import Theorems.hex_6f.hex_c3.Thm_SPGT_S9B_claim1
import Theorems.hex_e3.hex_bd.Thm_SPGT_S9B_claim2
import Theorems.hex_5c.hex_44.Thm_SPGT_S9B_claim3
import Theorems.hex_d9.hex_b2.Thm_SPGT_S9B_final
import Theorems.hex_67.hex_dd.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_vertex
import Theorems.hex_79.hex_40.Thm_SPGT_S9_bsp_compl
import Theorems.hex_0f.hex_84.Thm_SPGT_Tools_isBerge_compl

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9w_par_compl {V : Type*} (G : SimpleGraph V) (A C B X Z Y : Set V)
    (hne : ∀ u ∈ A ∪ C ∪ B, ∀ v ∈ X ∪ Z ∪ Y, u ≠ v)
    (h : IsParallel G A C B X Z Y) : IsParallel Gᶜ X Z Y B C A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    refine ⟨(hne v (by rcases hv with h | h <;> simp [h]) u (by simp [hu])).symm, h3 u hu v hv⟩
  · intro u hu v hv
    refine ⟨(hne v (by rcases hv with h | h <;> simp [h]) u (by simp [hu])).symm, h4 u hu v hv⟩
  · intro u hu v hv hc
    exact hc.2 (h2 u hu v (by rcases hv with h | h; exact Or.inl h; exact Or.inr h))
  · intro u hu v hv hc
    exact hc.2 (h1 u hu v (by rcases hv with h | h; exact Or.inl h; exact Or.inr h))

theorem S9w_par_rev {V : Type*} (G : SimpleGraph V) (A C B X Z Y : Set V) :
    IsParallel G A C B X Z Y → IsParallel G B C A Y Z X := by
  rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩

theorem S9w_verts_swap {V : Type*} (L : Striation V) : L.swap.verts = L.verts := by
  simp only [Striation.verts, Striation.allStripVerts, Striation.allAntistripVerts,
    Striation.stripVerts, Striation.antistripVerts, Striation.swap]
  exact Set.union_comm _ _

theorem S9w_excl {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L)
    (i : Fin L.m) (j : Fin L.n) : ¬ (L.Par G i j ∧ L.CoPar G i j) := by
  rintro ⟨hp, hc⟩
  obtain ⟨a, ha⟩ := (h.1 i).2.2.2.1
  obtain ⟨x, hx⟩ := (h.2.1 j).2.2.2.1
  exact hc.2.2.2 x hx a (Or.inl ha) (hp.1 a ha x (Or.inl hx)).symm

theorem S9w_bool (a b c d A B C D : Prop) (ea : ¬ (a ∧ A)) (eb : ¬ (b ∧ B)) (ec : ¬ (c ∧ C))
    (ed : ¬ (d ∧ D)) (ta : a ∨ A) (tb : b ∨ B) (tc : c ∨ C) (td : d ∨ D)
    (h : (((a ∧ b) ∨ (A ∧ B)) ∧ ((c ∧ D) ∨ (C ∧ d))) ∨ (((a ∧ B) ∨ (A ∧ b)) ∧ ((c ∧ d) ∨ (C ∧ D)))) :
    (((A ∧ C) ∨ (a ∧ c)) ∧ ((B ∧ d) ∨ (b ∧ D))) ∨ (((A ∧ c) ∨ (a ∧ C)) ∧ ((B ∧ D) ∨ (b ∧ d))) := by
  have hA : A ↔ ¬ a := ⟨fun hA ha => ea ⟨ha, hA⟩, fun h => ta.resolve_left h⟩
  have hB : B ↔ ¬ b := ⟨fun hB hb => eb ⟨hb, hB⟩, fun h => tb.resolve_left h⟩
  have hC : C ↔ ¬ c := ⟨fun hC hc => ec ⟨hc, hC⟩, fun h => tc.resolve_left h⟩
  have hD : D ↔ ¬ d := ⟨fun hD hd => ed ⟨hd, hD⟩, fun h => td.resolve_left h⟩
  rw [hA, hB, hC, hD] at h ⊢
  rcases Classical.em a with ha | ha <;> rcases Classical.em b with hb | hb <;>
    rcases Classical.em c with hc | hc <;> rcases Classical.em d with hd | hd <;> simp_all

theorem S9w_twist_transfer {V : Type*} (G : SimpleGraph V) (L : Striation V) (k k' : Fin L.m)
    (i i' : Fin L.n) (htw : L.IsTwist G k k' i i')
    (e1 : ¬ (L.Par G k i ∧ L.CoPar G k i)) (e2 : ¬ (L.Par G k' i ∧ L.CoPar G k' i))
    (e3 : ¬ (L.Par G k i' ∧ L.CoPar G k i')) (e4 : ¬ (L.Par G k' i' ∧ L.CoPar G k' i'))
    (t1 : L.Par G k i ∨ L.CoPar G k i) (t2 : L.Par G k' i ∨ L.CoPar G k' i)
    (t3 : L.Par G k i' ∨ L.CoPar G k i') (t4 : L.Par G k' i' ∨ L.CoPar G k' i')
    (tP : ∀ i j, L.Par G i j → L.swap.CoPar Gᶜ j i)
    (tC : ∀ i j, L.CoPar G i j → L.swap.Par Gᶜ j i) :
    L.swap.IsTwist Gᶜ i i' k k' := by
  have key := S9w_bool _ _ _ _ _ _ _ _ e1 e2 e3 e4 t1 t2 t3 t4 htw
  simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tC _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tP _ _ y⟩
    · rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tP _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tC _ _ y⟩
  · right
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tP _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tC _ _ y⟩
    · rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tC _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tP _ _ y⟩

theorem S9w_swap {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L) :
    IsStriation Gᶜ L.swap := by
  classical
  have h0 := h
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, htw1, htw2⟩ := h
  have hne : ∀ (i : Fin L.m) (j : Fin L.n), ∀ u ∈ L.A i ∪ L.C i ∪ L.B i,
      ∀ v ∈ L.X j ∪ L.Z j ∪ L.Y j, u ≠ v :=
    fun i j u hu v hv huv => Set.disjoint_left.mp (hdST i j) hu (huv ▸ hv)
  have hne' : ∀ (i : Fin L.m) (j : Fin L.n), ∀ u ∈ L.A i ∪ L.C i ∪ L.B i,
      ∀ v ∈ L.Y j ∪ L.Z j ∪ L.X j, u ≠ v := by
    intro i j u hu v hv
    apply hne i j u hu v
    rcases hv with (h | h) | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
  -- relation transfer
  have tP : ∀ i j, L.Par G i j → L.swap.CoPar Gᶜ j i := fun i j hp =>
    S9w_par_compl G _ _ _ _ _ _ (hne i j) hp
  have tC : ∀ i j, L.CoPar G i j → L.swap.Par Gᶜ j i := fun i j hc =>
    S9w_par_rev _ _ _ _ _ _ _ (S9w_par_compl G _ _ _ _ _ _ (hne' i j) hc)
  have hex := S9w_excl G L h0
  refine ⟨hT, ?_, hdT, hdS, fun i j => (hdST j i).symm, hrT, ?_, hn, hm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [compl_compl]; exact hS
  · rw [compl_compl]; exact hrS
  · intro i i' hii' u hu v hv hc
    exact hc.2 (hcompT i i' hii' u hu v hv)
  · intro j j' hjj' u hu v hv
    refine ⟨fun huv => ?_, hantiS j j' hjj' u hu v hv⟩
    subst huv
    exact Set.disjoint_left.mp (hdS j j' hjj') hu hv
  · intro i j
    rcases hpar j i with hp | hc
    · exact Or.inr (tP j i hp)
    · exact Or.inl (tC j i hc)
  · intro i i' hii'
    obtain ⟨k, k', hkk', htw⟩ := htw2 i i' hii'
    exact ⟨k, k', hkk', S9w_twist_transfer G L k k' i i' htw (hex k i) (hex k' i) (hex k i') (hex k' i')
      (hpar k i) (hpar k' i) (hpar k i') (hpar k' i') tP tC⟩
  · intro j j' hjj'
    obtain ⟨l, l', hll', htw⟩ := htw1 j j' hjj'
    refine ⟨l, l', hll', ?_⟩
    have := S9w_twist_transfer G L j j' l l' htw (hex j l) (hex j' l) (hex j l') (hex j' l')
      (hpar j l) (hpar j' l) (hpar j l') (hpar j' l') tP tC
    simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree] at this ⊢
    tauto

theorem S9w_swap_maximal {V : Type*} (G : SimpleGraph V) (L : Striation V)
    (h : IsMaximalStriation G L) : IsMaximalStriation Gᶜ L.swap := by
  refine ⟨S9w_swap G L h.1, fun L' hL' hsub => ?_⟩
  have h2 := S9w_swap Gᶜ L' hL'
  rw [compl_compl] at h2
  apply h.2 L'.swap h2
  rw [S9w_verts_swap, ← S9w_verts_swap L]; exact hsub

theorem S9Bm_rung_mem {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) {v : V} (hv : v ∈ p) : v ∈ A ∪ C ∪ B := by
  obtain ⟨_, a, b, _, _, hA, hB, hC⟩ := h
  by_cases hva : v = a
  · exact Or.inl (Or.inl ((hA v hv).2 hva))
  by_cases hvb : v = b
  · exact Or.inr ((hB v hv).2 hvb)
  exact Or.inl (Or.inr (hC v hv hva hvb))

theorem S9Bm_res_swap {V : Type*} (G : SimpleGraph V) (L : Striation V) (f : V) (hf : f ∉ L.verts) :
    ResolvesStriation Gᶜ L.swap {v | v ∈ L.swap.verts ∧ Gᶜ.Adj f v} ↔
      IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v} := by
  have hset : L.swap.verts \ {v | v ∈ L.swap.verts ∧ Gᶜ.Adj f v} =
      {v | v ∈ L.verts ∧ G.Adj f v} := by
    rw [S9w_verts_swap]; ext v
    simp only [Set.mem_diff, Set.mem_setOf_eq, SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨hv, ?_⟩
      by_contra hc
      exact h ⟨hv, fun e => by subst e; exact hf hv, hc⟩
    · rintro ⟨hv, h⟩
      exact ⟨hv, fun hh => hh.2.2 h⟩
  unfold ResolvesStriation
  rw [hset, compl_compl]
  exact Iff.rfl

theorem S9Bm_excl {V : Type*} (G : SimpleGraph V) (L : Striation V) (hL : IsStriation G L)
    (X : Set V) : ¬ (IsLocalForStriation G L X ∧ ResolvesStriation G L X) := by
  rintro ⟨hloc, hres⟩
  have hm : 2 ≤ L.m := hL.2.2.2.2.2.2.2.1
  have key : ∀ i : Fin L.m, (X ∩ L.stripVerts i).Nonempty := by
    intro i
    obtain ⟨a, ha⟩ := (hL.1 i).2.2.2.1
    obtain ⟨p, hp, -⟩ := (hL.1 i).2.2.2.2.2 a (Or.inl (Or.inl ha))
    obtain ⟨v, hvp, hv⟩ := hres.2.2.1 i p (by rw [compl_compl]; exact hp)
    have hvS : v ∈ L.stripVerts i := S9Bm_rung_mem hp hvp
    have hvV : v ∈ L.verts := Or.inl (Set.mem_iUnion.2 ⟨i, hvS⟩)
    refine ⟨v, ?_, hvS⟩
    by_contra hx
    exact hv ⟨hvV, hx⟩
  have := hloc.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (key _) (key _)
  simp [Fin.ext_iff] at this

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L) :
    IsDoubleSplit G ∨ AdmitsBalancedSkewPartition G ∨ IsProperTwoJoin G ∨
      IsProperTwoJoin Gᶜ := by
  classical
  have hGc : IsBerge Gᶜ := (SPGT.Tools.isBerge_compl G).2 hG
  have hEnlc : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ :=
    ⟨hEnl.2, by rw [compl_compl]; exact hEnl.1⟩
  have hOvc : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ :=
    ⟨hOv.2, by rw [compl_compl]; exact hOv.1⟩
  have hLc : IsMaximalStriation Gᶜ L.swap := S9w_swap_maximal G L hL
  have h94 := fun f hf =>
    StrongPerfectGraph.DoubleSplit.maximal_striation_vertex G hG hEnl hOv L hL f hf
  have hsw := fun f hf => S9Bm_res_swap G L f hf
  have hex := fun X => S9Bm_excl G L hL.1 X
  by_cases h1 : ∃ f, f ∉ L.verts ∧ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} ∧
      ∃ s ∈ L.allStripVerts, ¬ G.Adj f s
  · obtain ⟨f, hf, hr, s, hs, hfs⟩ := h1
    exact Or.inr (Or.inl (SPGT.S9B.claim1 G hG hEnl hOv L hL f hf hr s hs hfs))
  by_cases h1' : ∃ f, f ∉ L.verts ∧ ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} ∧
      ∃ t ∈ L.allAntistripVerts, G.Adj f t
  · obtain ⟨f, hf, hr, t, ht, hft⟩ := h1'
    have hloc := (h94 f hf).resolve_right hr
    have hf' : f ∉ L.swap.verts := by rw [S9w_verts_swap]; exact hf
    have := SPGT.S9B.claim1 Gᶜ hGc hEnlc hOvc L.swap hLc f hf' ((hsw f hf).2 hloc) t ht
      (fun h => h.2 hft)
    exact Or.inr (Or.inl (SPGT.S9.bsp_compl G this))
  have hN : ∀ f, f ∉ L.verts → ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ s ∈ L.allStripVerts, G.Adj f s :=
    fun f hf hr s hs => by_contra fun h => h1 ⟨f, hf, hr, s, hs, h⟩
  have hM : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ t ∈ L.allAntistripVerts, ¬ G.Adj f t :=
    fun f hf hr t ht h => h1' ⟨f, hf, hr, t, ht, h⟩
  by_cases hNe : ∃ f, f ∉ L.verts ∧ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v}
  · by_cases hMe : ∃ f, f ∉ L.verts ∧ ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v}
    · obtain ⟨f₁, hf₁, h₁⟩ := hNe
      obtain ⟨f₂, hf₂, h₂⟩ := hMe
      exact Or.inr (Or.inl (SPGT.S9B.claim2 G hG hEnl hOv L hL hN hM f₁ hf₁ h₁ f₂ hf₂ h₂))
    · obtain ⟨f₀, hf₀, -⟩ := hNe
      have hres : ∀ f, f ∉ L.verts → ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} :=
        fun f hf => by_contra fun hc => hMe ⟨f, hf, hc⟩
      have hN' : ∀ f, f ∉ L.swap.verts →
          ¬ ResolvesStriation Gᶜ L.swap {v | v ∈ L.swap.verts ∧ Gᶜ.Adj f v} := by
        intro f hf h
        rw [S9w_verts_swap] at hf
        exact hex _ ⟨(hsw f hf).1 h, hres f hf⟩
      have hM' : ∀ f, f ∉ L.swap.verts → ∀ t ∈ L.swap.allAntistripVerts, ¬ Gᶜ.Adj f t := by
        intro f hf t ht h
        rw [S9w_verts_swap] at hf
        exact h.2 (hN f hf (hres f hf) t ht)
      rcases SPGT.S9B.final Gᶜ hGc hEnlc hOvc L.swap hLc hN' hM' f₀
          (by rw [S9w_verts_swap]; exact hf₀) with h | h
      · exact Or.inr (Or.inl (SPGT.S9.bsp_compl G h))
      · exact Or.inr (Or.inr (Or.inr h))
  · by_cases hMe : ∃ f, f ∉ L.verts ∧ ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v}
    · obtain ⟨f₀, hf₀, -⟩ := hMe
      have hN' : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} :=
        fun f hf h => hNe ⟨f, hf, h⟩
      rcases SPGT.S9B.final G hG hEnl hOv L hL hN' (fun f hf => hM f hf (hN' f hf)) f₀ hf₀ with
        h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have hV : ∀ v : V, v ∈ L.verts := by
        intro v
        by_contra hv
        by_cases hr : ResolvesStriation G L {u | u ∈ L.verts ∧ G.Adj v u}
        · exact hNe ⟨v, hv, hr⟩
        · exact hMe ⟨v, hv, hr⟩
      rcases SPGT.S9B.claim3 G hG L hL.1 hV with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
