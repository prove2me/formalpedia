-- Prove2me | solution 1 for GnpColoring.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T05:25:52.153135+00:00
-- url     : https://prove2.me/submissions/71cecbd5-7a19-4b47-88dc-50f0c3d9640b

import Mathlib
import Definitions.hex_73.hex_67.Def_GnpColoring_IsValidPartition
import Definitions.hex_ce.hex_13.Def_GnpColoring_blockChain
import Definitions.hex_22.hex_bf.Def_GnpColoring_blockGen
import Definitions.hex_83.hex_1a.Def_GnpColoring_KernelOnlyConstants
import Definitions.hex_65.hex_cb.Def_GnpColoring_alphaW
import Definitions.hex_1a.hex_05.Def_GnpColoring_deltaBar
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_9f.hex_de.Def_SpinGirth5_heatBath

open scoped Classical
open Finset

namespace GnpColoring

private lemma properColoringDist_nonneg {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 ≤ MarkovMixing.properColoringDist G q x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs
  · positivity
  · rfl

private lemma properColoringDist_pos_iff {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 < MarkovMixing.properColoringDist G q x ↔ MarkovMixing.IsProperColoring G x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have hcard : 0 < Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} :=
        Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩
      positivity
  · constructor
    · intro hlt; linarith
    · intro hx; exact False.elim (h hx)

private lemma deg_le_deltaBar_of_globalBreakpoint {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C : ℝ} (hd : 0 < d) (hA : 0 < A) (hα : 1 < alphaW C d)
    {v : Fin n} (hv : v ∈ globalBreakpoints G d η A C) :
    (G.degree v : ℝ) ≤ deltaBar d η := by
  rw [globalBreakpoints, mem_filter] at hv
  have h0 := hv.2 0 v SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp)
  simp only [SimpleGraph.Walk.support_nil, List.map_singleton, List.prod_singleton] at h0
  by_contra hgt
  push Not at hgt
  have hvw : vertexWeight G d η A C v = alphaW C d ^ A * (G.degree v : ℝ) / d := by
    simp [vertexWeight, not_le.mpr hgt]
  have hd_lt : d < (G.degree v : ℝ) := by
    have hpow : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    have : deltaBar d η = d + d ^ ((1 : ℝ) / 2 + η) := rfl
    linarith
  have h1 : 1 < alphaW C d ^ A := Real.one_lt_rpow hα hA
  have h2 : 1 < (G.degree v : ℝ) / d := (one_lt_div hd).mpr hd_lt
  have h3 : 1 < alphaW C d ^ A * ((G.degree v : ℝ) / d) := one_lt_mul_of_lt_of_le h1 h2.le
  rw [mul_div_assoc] at hvw
  linarith

private lemma inducedEdgeCount_insert {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) {v u₀ : Fin n} (hv : v ∉ U) (hu₀ : u₀ ∈ U) (hadj : G.Adj v u₀) :
    inducedEdgeCount G U + 1 ≤ inducedEdgeCount G (insert v U) := by
  dsimp only [inducedEdgeCount]
  let S₀ := (U ×ˢ U).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let S₁ := ((insert v U) ×ˢ (insert v U)).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let e : Fin n × Fin n := if v < u₀ then (v, u₀) else (u₀, v)
  have he_S₁ : e ∈ S₁ := by
    simp only [S₁, mem_filter, mem_product, mem_insert, e]
    split_ifs with hvu
    · exact ⟨⟨Or.inl rfl, Or.inr hu₀⟩, hvu, hadj⟩
    · have huv : u₀ < v := lt_of_le_of_ne (not_lt.mp hvu) (G.ne_of_adj hadj).symm
      exact ⟨⟨Or.inr hu₀, Or.inl rfl⟩, huv, hadj.symm⟩
  have he_not_S₀ : e ∉ S₀ := by
    simp only [S₀, mem_filter, mem_product, e]
    split_ifs <;> intro h <;> exact hv (by tauto)
  have hsub : S₀ ⊆ S₁.erase e := by
    intro p hp
    rw [mem_erase]
    refine ⟨fun hpe => he_not_S₀ (hpe ▸ hp), ?_⟩
    simp only [S₀, S₁, mem_filter, mem_product, mem_insert] at hp ⊢
    exact ⟨⟨Or.inr hp.1.1, Or.inr hp.1.2⟩, hp.2⟩
  have hle : S₀.card ≤ (S₁.erase e).card := card_le_card hsub
  rw [card_erase_of_mem he_S₁] at hle
  have hpos : 1 ≤ S₁.card := card_pos.mpr ⟨e, he_S₁⟩
  dsimp only [S₀, S₁] at hle hpos
  omega

private lemma two_mul_inducedEdgeCount_eq_sum_deg {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) :
    2 * inducedEdgeCount G U = ∑ u ∈ U, (U.filter fun w => G.Adj u w).card := by
  dsimp only [inducedEdgeCount]
  let A := (U ×ˢ U).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let B := (U ×ˢ U).filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ G.Adj p.1 p.2)
  let C := (U ×ˢ U).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]
    intro p hpA hpB
    simp only [A, B, mem_filter] at hpA hpB
    omega
  have hAB_union : A ∪ B = C := by
    ext p
    simp only [A, B, C, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨hU, _, hadj⟩ | ⟨hU, _, hadj⟩) <;> exact ⟨hU, hadj⟩
    · rintro ⟨hU, hadj⟩
      rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
      · exact Or.inl ⟨hU, h1, hadj⟩
      · exact False.elim (G.ne_of_adj hadj h1)
      · exact Or.inr ⟨hU, h1, hadj⟩
  have hB_eq : B.card = A.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [B, A, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
      simp only [B, A, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
  have hC_eq : C.card = ∑ u ∈ U, (U.filter fun w => G.Adj u w).card := by
    simp only [C, card_filter, sum_product]
  have hCA : C.card = 2 * A.card := by
    rw [← hAB_union, card_union_of_disjoint hAB_disj, hB_eq]; omega
  dsimp only [A] at hCA
  omega

private lemma exists_edge_crossing_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    {B U : Finset (Fin n)} (hconn : (G.induce (B : Set (Fin n))).Connected)
    (hUB : U ⊆ B) (hneU : U.Nonempty) (hsub : U ≠ B) :
    ∃ a ∈ U, ∃ b ∈ B \ U, G.Adj a b := by
  have hBU : (B \ U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    exact hsub (Subset.antisymm hUB h)
  rcases hneU with ⟨u₀, hu₀⟩
  rcases hBU with ⟨w₀, hw₀⟩
  rw [mem_sdiff] at hw₀
  obtain ⟨p⟩ := hconn ⟨u₀, hUB hu₀⟩ ⟨w₀, hw₀.1⟩
  have hwalk : ∀ (x y : B) (q : (G.induce (B : Set (Fin n))).Walk x y),
      x.1 ∈ U → y.1 ∉ U → ∃ a ∈ U, ∃ b ∈ B \ U, G.Adj a b := by
    intro x y q hx hy
    induction q with
    | nil => exact False.elim (hy hx)
    | @cons x z y hxz q ih =>
      by_cases hz : z.1 ∈ U
      · exact ih hz hy
      · exact ⟨x.1, hx, z.1, mem_sdiff.mpr ⟨z.2, hz⟩, hxz⟩
  exact hwalk ⟨u₀, hUB hu₀⟩ ⟨w₀, hw₀.1⟩ p hu₀ hw₀.2

private lemma exists_deg_le_two_of_treeOrUnicyclic {n : ℕ} (G : SimpleGraph (Fin n))
    {B : Finset (Fin n)} (hB : IsTreeOrUnicyclic G B)
    {U : Finset (Fin n)} (hUB : U ⊆ B) (hneU : U.Nonempty) :
    ∃ u ∈ U, (U.filter fun w => G.Adj u w).card ≤ 2 := by
  have hconn : (G.induce (B : Set (Fin n))).Connected := by
    rcases hB with h | h <;> exact h.1
  have hE_le : inducedEdgeCount G B ≤ B.card := by
    rcases hB with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hgrow : ∀ (k : ℕ) (W : Finset (Fin n)), W ⊆ B → W.Nonempty → (B \ W).card = k →
      inducedEdgeCount G W + B.card ≤ inducedEdgeCount G B + W.card := by
    intro k
    induction k with
    | zero =>
      intro W hWB _ hk
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hk
      have : W = B := Subset.antisymm hWB hk
      subst this; omega
    | succ k ih =>
      intro W hWB hneW hk
      have hne_eq : W ≠ B := by
        intro h; subst h; simp at hk
      obtain ⟨a, ha, b, hb, hadj⟩ := exists_edge_crossing_of_connected G hconn hWB hneW hne_eq
      rw [mem_sdiff] at hb
      let W' := insert b W
      have hW'B : W' ⊆ B := insert_subset_iff.mpr ⟨hb.1, hWB⟩
      have hcardW' : W'.card = W.card + 1 := card_insert_of_notMem hb.2
      have hk' : (B \ W').card = k := by
        have hsub : B \ W' = (B \ W).erase b := by
          ext z; simp only [W', mem_sdiff, mem_erase, mem_insert]; tauto
        rw [hsub, card_erase_of_mem (mem_sdiff.mpr hb), hk]; simp
      have hih := ih W' hW'B ⟨b, mem_insert_self _ _⟩ hk'
      have hedge := inducedEdgeCount_insert G W hb.2 ha hadj.symm
      dsimp only [W'] at hcardW' hih
      omega
  by_contra hno
  push Not at hno
  have hsum : 3 * U.card ≤ 2 * inducedEdgeCount G U := by
    rw [two_mul_inducedEdgeCount_eq_sum_deg]
    calc 3 * U.card = ∑ _u ∈ U, 3 := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ u ∈ U, (U.filter fun w => G.Adj u w).card := sum_le_sum fun u hu => hno u hu
  have hU_ge4 : 4 ≤ U.card := by
    rcases hneU with ⟨u₀, hu₀⟩
    have h1 := hno u₀ hu₀
    have h2 : (U.filter fun w => G.Adj u₀ w).card ≤ (U.erase u₀).card := by
      refine card_le_card fun w hw => ?_
      rw [mem_filter] at hw
      exact mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
    rw [card_erase_of_mem hu₀] at h2
    omega
  have hEU : U.card + 2 ≤ inducedEdgeCount G U := by omega
  have hg := hgrow (B \ U).card U hUB hneU rfl
  omega

private def IsProperOn {n q : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : Fin n → Fin q) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → f a ≠ f b

private lemma exists_properOn {n q : ℕ} (G : SimpleGraph (Fin n)) (hq : 4 ≤ q)
    {B : Finset (Fin n)} (hB : IsTreeOrUnicyclic G B) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k → U ⊆ B → ∃ f : Fin n → Fin q, IsProperOn G U f := by
  intro k
  induction k with
  | zero =>
    intro U hUk _
    rw [card_eq_zero] at hUk; subst hUk
    exact ⟨fun _ => ⟨0, by omega⟩, fun a ha => by simp at ha⟩
  | succ k ih =>
    intro U hUk hUB
    have hne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu, hdeg⟩ := exists_deg_le_two_of_treeOrUnicyclic G hB hUB hne
    let U' := U.erase u
    have hU'k : U'.card = k := by rw [card_erase_of_mem hu, hUk]; simp
    have hU'B : U' ⊆ B := Subset.trans (erase_subset _ _) hUB
    obtain ⟨f, hf⟩ := ih U' hU'k hU'B
    let forb := (U.filter fun w => G.Adj u w).image f
    have hforb : forb.card < (univ : Finset (Fin q)).card := by
      have h1 : forb.card ≤ (U.filter fun w => G.Adj u w).card := card_image_le
      rw [card_fin]; omega
    obtain ⟨c, hc⟩ := exists_mem_notMem_of_card_lt_card hforb
    rcases hc with ⟨_, hc⟩
    rw [mem_image] at hc
    refine ⟨Function.update f u c, fun a ha b hb hadj => ?_⟩
    by_cases hau : a = u
    · subst hau
      have hbu : b ≠ a := (G.ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hbu]
      intro heq
      apply hc
      exact ⟨b, mem_filter.mpr ⟨hb, hadj⟩, heq.symm⟩
    · by_cases hbu : b = u
      · subst hbu
        rw [Function.update_self, Function.update_of_ne hau]
        intro heq
        apply hc
        exact ⟨a, mem_filter.mpr ⟨ha, hadj.symm⟩, heq⟩
      · rw [Function.update_of_ne hau, Function.update_of_ne hbu]
        exact hf a (mem_erase.mpr ⟨hau, ha⟩) b (mem_erase.mpr ⟨hbu, hb⟩) hadj

private inductive StepOn {n q : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    (Fin n → Fin q) → (Fin n → Fin q) → Prop
  | step {f : Fin n → Fin q} {u : Fin n} {c : Fin q}
      (hu : u ∈ U) (hprop : IsProperOn G U (Function.update f u c)) :
      StepOn G U f (Function.update f u c)

private lemma reachableOn_of_treeOrUnicyclic {n q : ℕ} (G : SimpleGraph (Fin n)) (hq : 4 ≤ q)
    {B : Finset (Fin n)} (hB : IsTreeOrUnicyclic G B) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k → U ⊆ B →
      ∀ f₀ f₁ : Fin n → Fin q, IsProperOn G U f₀ → IsProperOn G U f₁ →
        (∀ w, w ∉ U → f₀ w = f₁ w) →
        Relation.ReflTransGen (StepOn G U) f₀ f₁ := by
  intro k
  induction k with
  | zero =>
    intro U hUk _ f₀ f₁ _ _ hag
    rw [card_eq_zero] at hUk; subst hUk
    have : f₀ = f₁ := funext fun w => hag w (by simp)
    rw [this]
  | succ k ih =>
    intro U hUk hUB f₀ f₁ hf₀ hf₁ hag
    have hne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu, hdeg⟩ := exists_deg_le_two_of_treeOrUnicyclic G hB hUB hne
    let U' := U.erase u
    have hU'k : U'.card = k := by rw [card_erase_of_mem hu, hUk]; simp
    have hU'B : U' ⊆ B := Subset.trans (erase_subset _ _) hUB
    let f₀' := Function.update f₀ u (f₁ u)
    have hf₀' : IsProperOn G U' f₀' := fun a ha b hb hadj => by
      have hau : a ≠ u := (mem_erase.mp ha).1
      have hbu : b ≠ u := (mem_erase.mp hb).1
      dsimp only [f₀']
      rw [Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hf₀ a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hadj
    have hf₁' : IsProperOn G U' f₁ := fun a ha b hb hadj =>
      hf₁ a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hadj
    have hag' : ∀ w, w ∉ U' → f₀' w = f₁ w := by
      intro w hw
      by_cases hwu : w = u
      · subst hwu; simp [f₀']
      · have hwU : w ∉ U := fun h => hw (mem_erase.mpr ⟨hwu, h⟩)
        simp [f₀', Function.update_of_ne hwu, hag w hwU]
    have hchain := ih U' hU'k hU'B f₀' f₁ hf₀' hf₁' hag'
    have hlift : ∀ g₁ : Fin n → Fin q, Relation.ReflTransGen (StepOn G U') f₀' g₁ →
        ∀ g₀ : Fin n → Fin q, IsProperOn G U g₀ →
          (∀ w, w ≠ u → g₀ w = f₀' w) →
          ∃ g_end : Fin n → Fin q, Relation.ReflTransGen (StepOn G U) g₀ g_end ∧
            IsProperOn G U g_end ∧ ∀ w, w ≠ u → g_end w = g₁ w := by
      intro g₁ hgen
      induction hgen with
      | refl =>
        intro g₀ hg₀ hagg
        exact ⟨g₀, Relation.ReflTransGen.refl, hg₀, hagg⟩
      | @tail g₁ g₂ _ hstep ihg =>
        intro g₀ hg₀ hagg
        obtain ⟨curr, hreach, hcurr_prop, hcurr_eq⟩ := ihg g₀ hg₀ hagg
        cases hstep with
        | @step v c hv hprop_g₂ =>
          have hvu : v ≠ u := (mem_erase.mp hv).1
          have hvU : v ∈ U := (mem_erase.mp hv).2
          by_cases hcol : G.Adj u v ∧ curr u = c
          · let forb := insert c ((U.filter fun w => G.Adj u w).image curr)
            have hforb : forb.card < (univ : Finset (Fin q)).card := by
              have h1 : forb.card ≤ ((U.filter fun w => G.Adj u w).image curr).card + 1 :=
                card_insert_le _ _
              have h2 : ((U.filter fun w => G.Adj u w).image curr).card ≤
                  (U.filter fun w => G.Adj u w).card := card_image_le
              rw [card_fin]; omega
            obtain ⟨cu, hcu⟩ := exists_mem_notMem_of_card_lt_card hforb
            rcases hcu with ⟨_, hcu⟩
            rw [mem_insert, mem_image] at hcu
            push Not at hcu
            let curr1 := Function.update curr u cu
            have hcurr1_prop : IsProperOn G U curr1 := fun a ha b hb hadj => by
              by_cases hau : a = u
              · subst hau
                have hba : b ≠ a := (G.ne_of_adj hadj).symm
                dsimp only [curr1]
                rw [Function.update_self, Function.update_of_ne hba]
                exact fun heq => hcu.2 b (mem_filter.mpr ⟨hb, hadj⟩) heq.symm
              · by_cases hbu : b = u
                · subst hbu
                  dsimp only [curr1]
                  rw [Function.update_self, Function.update_of_ne hau]
                  exact fun heq => hcu.2 a (mem_filter.mpr ⟨ha, hadj.symm⟩) heq
                · dsimp only [curr1]
                  rw [Function.update_of_ne hau, Function.update_of_ne hbu]
                  exact hcurr_prop a ha b hb hadj
            let curr2 := Function.update curr1 v c
            have hcurr2_prop : IsProperOn G U curr2 := fun a ha b hb hadj => by
              by_cases hav : a = v
              · subst hav
                have hba : b ≠ a := (G.ne_of_adj hadj).symm
                dsimp only [curr2]
                rw [Function.update_self, Function.update_of_ne hba]
                by_cases hbu : b = u
                · subst hbu; simp only [curr1, Function.update_self]; exact Ne.symm hcu.1
                · have hbU' : b ∈ U' := mem_erase.mpr ⟨hbu, hb⟩
                  have h1 : curr1 b = curr b := Function.update_of_ne hbu _ _
                  have h2 : curr b = g₁ b := hcurr_eq b hbu
                  have h3 := hprop_g₂ a hv b hbU' hadj
                  rw [Function.update_self, Function.update_of_ne hba] at h3
                  rw [h1, h2]; exact h3
              · by_cases hbv : b = v
                · subst hbv
                  dsimp only [curr2]
                  rw [Function.update_self, Function.update_of_ne hav]
                  by_cases hau : a = u
                  · subst hau; simp only [curr1, Function.update_self]; exact hcu.1
                  · have haU' : a ∈ U' := mem_erase.mpr ⟨hau, ha⟩
                    have h1 : curr1 a = curr a := Function.update_of_ne hau _ _
                    have h2 : curr a = g₁ a := hcurr_eq a hau
                    have h3 := hprop_g₂ a haU' b hv hadj
                    rw [Function.update_self, Function.update_of_ne hav] at h3
                    rw [h1, h2]; exact h3
                · dsimp only [curr2]
                  rw [Function.update_of_ne hav, Function.update_of_ne hbv]
                  exact hcurr1_prop a ha b hb hadj
            refine ⟨curr2, (hreach.tail (StepOn.step hu hcurr1_prop)).tail (StepOn.step hvU hcurr2_prop),
              hcurr2_prop, fun w hwu => ?_⟩
            by_cases hwv : w = v
            · subst hwv; simp [curr2]
            · simp [curr2, curr1, Function.update_of_ne hwv, Function.update_of_ne hwu, hcurr_eq w hwu]
          · let curr2 := Function.update curr v c
            have hcurr2_prop : IsProperOn G U curr2 := fun a ha b hb hadj => by
              by_cases hav : a = v
              · subst hav
                have hba : b ≠ a := (G.ne_of_adj hadj).symm
                dsimp only [curr2]
                rw [Function.update_self, Function.update_of_ne hba]
                by_cases hbu : b = u
                · subst hbu
                  intro heq
                  exact hcol ⟨hadj.symm, heq.symm⟩
                · have hbU' : b ∈ U' := mem_erase.mpr ⟨hbu, hb⟩
                  have h2 : curr b = g₁ b := hcurr_eq b hbu
                  have h3 := hprop_g₂ a hv b hbU' hadj
                  rw [Function.update_self, Function.update_of_ne hba] at h3
                  rw [h2]; exact h3
              · by_cases hbv : b = v
                · subst hbv
                  dsimp only [curr2]
                  rw [Function.update_self, Function.update_of_ne hav]
                  by_cases hau : a = u
                  · subst hau
                    intro heq
                    exact hcol ⟨hadj, heq⟩
                  · have haU' : a ∈ U' := mem_erase.mpr ⟨hau, ha⟩
                    have h2 : curr a = g₁ a := hcurr_eq a hau
                    have h3 := hprop_g₂ a haU' b hv hadj
                    rw [Function.update_self, Function.update_of_ne hav] at h3
                    rw [h2]; exact h3
                · dsimp only [curr2]
                  rw [Function.update_of_ne hav, Function.update_of_ne hbv]
                  exact hcurr_prop a ha b hb hadj
            refine ⟨curr2, hreach.tail (StepOn.step hvU hcurr2_prop), hcurr2_prop, fun w hwu => ?_⟩
            by_cases hwv : w = v
            · subst hwv; simp [curr2]
            · simp [curr2, Function.update_of_ne hwv, hcurr_eq w hwu]
    obtain ⟨g_end, hreach_end, _, hagree_end⟩ := hlift f₁ hchain f₀ hf₀ (fun w hwu => by
      simp [f₀', Function.update_of_ne hwu])
    have hfin : Function.update g_end u (f₁ u) = f₁ := by
      ext w
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [Function.update_of_ne hwu, hagree_end w hwu]
    have hlast : StepOn G U g_end (Function.update g_end u (f₁ u)) :=
      StepOn.step hu (hfin.symm ▸ hf₁)
    rw [← hfin]
    exact hreach_end.tail hlast

private lemma blockOf_self {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) :
    v ∈ blockOf G S v := by
  simp only [blockOf, mem_filter, mem_univ, true_and]
  exact ⟨hv, SimpleGraph.Walk.nil, fun w hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hv⟩

private lemma blockOf_mem_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {v u w : Fin n} (hu : u ∈ blockOf G S v) (hw : w ∉ S) (hadj : G.Adj u w) :
    w ∈ blockOf G S v := by
  simp only [blockOf, mem_filter, mem_univ, true_and] at hu ⊢
  rcases hu with ⟨hv, p, hp⟩
  refine ⟨hv, p.concat hadj, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hzp | rfl
  · exact hp z hzp
  · exact hw

private lemma blockOf_eq_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {u v : Fin n}
    (hu : u ∈ blockOf G S v) : blockOf G S u = blockOf G S v := by
  simp only [blockOf, mem_filter, mem_univ, true_and] at hu
  rcases hu with ⟨hv, p, hp⟩
  have huS : u ∉ S := hp u p.end_mem_support
  ext w
  simp only [blockOf, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, q, hq⟩
    refine ⟨hv, p.append q, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with hzp | hzq
    · exact hp z hzp
    · exact hq z (List.mem_of_mem_tail hzq)
  · rintro ⟨_, q, hq⟩
    refine ⟨huS, p.reverse.append q, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with hzp | hzq
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzp
      exact hp z hzp
    · exact hq z (List.mem_of_mem_tail hzq)

private lemma mem_blockOf_not_mem_S {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {v u : Fin n} (hu : u ∈ blockOf G S v) : u ∉ S := by
  simp only [blockOf, mem_filter, mem_univ, true_and] at hu
  exact hu.2.choose_spec u hu.2.choose.end_mem_support

private lemma mem_blocks_not_mem_S {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {u : Fin n} (hu : u ∈ B) : u ∉ S := by
  rw [blocks, mem_image] at hB
  rcases hB with ⟨v, _, rfl⟩
  exact mem_blockOf_not_mem_S G S hu

private lemma mem_blocks_adj_mem {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {u w : Fin n} (hu : u ∈ B) (hw : w ∉ S)
    (hadj : G.Adj u w) : w ∈ B := by
  rw [blocks, mem_image] at hB
  rcases hB with ⟨v, _, rfl⟩
  exact blockOf_mem_of_mem G S hu hw hadj

private lemma blockOf_adj_mem {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {u w : Fin n} (hu : u ∉ S) (hw : w ∉ S) (hadj : G.Adj u w) :
    w ∈ blockOf G S u :=
  blockOf_mem_of_mem G S (blockOf_self G S hu) hw hadj

private def ProperStep {n q : ℕ} (G : SimpleGraph (Fin n)) (σ σ' : Fin n → Fin q) : Prop :=
  ∃ v c, σ' = Function.update σ v c ∧ MarkovMixing.IsProperColoring G σ'

private lemma recolor_vertex_in_block {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hdegS : ∀ s ∈ S, G.degree s + 2 ≤ q)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {u : Fin n} (huB : u ∈ B)
    (c : Fin q) :
    ∀ (k : ℕ) (σ : Fin n → Fin q), (S.filter fun s => G.Adj u s ∧ σ s = c).card = k →
      MarkovMixing.IsProperColoring G σ →
      (∀ w ∈ B, G.Adj u w → σ w ≠ c) →
      ∃ σ' : Fin n → Fin q, Relation.ReflTransGen (ProperStep G) σ σ' ∧
        (∀ w, w ∉ S → w ≠ u → σ' w = σ w) ∧ σ' u = c ∧ MarkovMixing.IsProperColoring G σ' := by
  intro k
  induction k with
  | zero =>
    intro σ hk hσ hfreeB
    rw [card_eq_zero, filter_eq_empty_iff] at hk
    let σ' := Function.update σ u c
    have hσ' : MarkovMixing.IsProperColoring G σ' := fun a b hadj => by
      by_cases hau : a = u
      · subst hau
        have hba : b ≠ a := (G.ne_of_adj hadj).symm
        dsimp only [σ']
        rw [Function.update_self, Function.update_of_ne hba]
        by_cases hbS : b ∈ S
        · have := hk hbS
          push Not at this
          exact (this hadj).symm
        · exact (hfreeB b (mem_blocks_adj_mem G S hB huB hbS hadj) hadj).symm
      · by_cases hbu : b = u
        · subst hbu
          dsimp only [σ']
          rw [Function.update_self, Function.update_of_ne hau]
          by_cases haS : a ∈ S
          · have := hk haS
            push Not at this
            exact this hadj.symm
          · exact hfreeB a (mem_blocks_adj_mem G S hB huB haS hadj.symm) hadj.symm
        · dsimp only [σ']
          rw [Function.update_of_ne hau, Function.update_of_ne hbu]
          exact hσ a b hadj
    exact ⟨σ', Relation.ReflTransGen.single ⟨u, c, rfl, hσ'⟩,
      fun w _ hwu => Function.update_of_ne hwu _ _, Function.update_self _ _ _, hσ'⟩
  | succ k ih =>
    intro σ hk hσ hfreeB
    have hne : (S.filter fun s => G.Adj u s ∧ σ s = c).Nonempty := card_pos.mp (by omega)
    rcases hne with ⟨s, hs⟩
    rw [mem_filter] at hs
    have hs_deg := hdegS s hs.1
    let forb := insert c ((G.neighborFinset s).image σ)
    have hforb : forb.card < (univ : Finset (Fin q)).card := by
      have h1 : forb.card ≤ ((G.neighborFinset s).image σ).card + 1 := card_insert_le _ _
      have h2 : ((G.neighborFinset s).image σ).card ≤ (G.neighborFinset s).card := card_image_le
      have h3 : (G.neighborFinset s).card = G.degree s := rfl
      rw [card_fin]; omega
    obtain ⟨c', hc'⟩ := exists_mem_notMem_of_card_lt_card hforb
    rcases hc' with ⟨_, hc'⟩
    rw [mem_insert, mem_image] at hc'
    push Not at hc'
    let σ₁ := Function.update σ s c'
    have hσ₁ : MarkovMixing.IsProperColoring G σ₁ := fun a b hadj => by
      by_cases has : a = s
      · subst has
        have hbs : b ≠ a := (G.ne_of_adj hadj).symm
        dsimp only [σ₁]
        rw [Function.update_self, Function.update_of_ne hbs]
        exact fun heq => hc'.2 b ((G.mem_neighborFinset a b).mpr hadj) heq.symm
      · by_cases hbs : b = s
        · subst hbs
          dsimp only [σ₁]
          rw [Function.update_self, Function.update_of_ne has]
          exact fun heq => hc'.2 a ((G.mem_neighborFinset b a).mpr hadj.symm) heq
        · dsimp only [σ₁]
          rw [Function.update_of_ne has, Function.update_of_ne hbs]
          exact hσ a b hadj
    have hfilt1 : S.filter (fun s' => G.Adj u s' ∧ σ₁ s' = c) =
        (S.filter fun s' => G.Adj u s' ∧ σ s' = c).erase s := by
      ext s'
      simp only [mem_filter, mem_erase, σ₁]
      constructor
      · rintro ⟨hs', hadj, hcol⟩
        by_cases hss' : s' = s
        · subst hss'; simp only [Function.update_self] at hcol; exact False.elim (hc'.1 hcol)
        · rw [Function.update_of_ne hss'] at hcol
          exact ⟨hss', hs', hadj, hcol⟩
      · rintro ⟨hss', hs', hadj, hcol⟩
        rw [Function.update_of_ne hss']
        exact ⟨hs', hadj, hcol⟩
    have hk1 : (S.filter fun s' => G.Adj u s' ∧ σ₁ s' = c).card = k := by
      rw [hfilt1, card_erase_of_mem (mem_filter.mpr hs), hk]; simp
    have hfreeB1 : ∀ w ∈ B, G.Adj u w → σ₁ w ≠ c := fun w hwB hadj => by
      have hws : w ≠ s := fun h => mem_blocks_not_mem_S G S hB hwB (h ▸ hs.1)
      dsimp only [σ₁]
      rw [Function.update_of_ne hws]
      exact hfreeB w hwB hadj
    obtain ⟨σ', hreach, hag, hsu, hσ'⟩ := ih σ₁ hk1 hσ₁ hfreeB1
    refine ⟨σ', Relation.ReflTransGen.head ⟨s, c', rfl, hσ₁⟩ hreach, fun w hwS hwu => ?_, hsu, hσ'⟩
    have hws : w ≠ s := fun h => hwS (h ▸ hs.1)
    dsimp only [σ₁] at hag
    rw [hag w hwS hwu, Function.update_of_ne hws]

private lemma properReachable_match_block {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hq : 4 ≤ q) (hdegS : ∀ s ∈ S, G.degree s + 2 ≤ q)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) (hTU : IsTreeOrUnicyclic G B)
    (σ τ : Fin n → Fin q) (hσ : MarkovMixing.IsProperColoring G σ) (hτ : MarkovMixing.IsProperColoring G τ) :
    ∃ σ' : Fin n → Fin q, Relation.ReflTransGen (ProperStep G) σ σ' ∧
      (∀ w, w ∉ S → w ∉ B → σ' w = σ w) ∧
      (∀ w ∈ B, σ' w = τ w) ∧
      MarkovMixing.IsProperColoring G σ' := by
  let f₁ : Fin n → Fin q := fun w => if w ∈ B then τ w else σ w
  have hf₀ : IsProperOn G B σ := fun a _ b _ hadj => hσ a b hadj
  have hf₁ : IsProperOn G B f₁ := fun a ha b hb hadj => by
    simp only [f₁, if_pos ha, if_pos hb]; exact hτ a b hadj
  have hchain := reachableOn_of_treeOrUnicyclic G hq hTU B.card B rfl Subset.rfl σ f₁ hf₀ hf₁
    (fun w hw => by simp [f₁, hw])
  have hlift : ∀ g : Fin n → Fin q, Relation.ReflTransGen (StepOn G B) σ g →
      ∃ σ' : Fin n → Fin q, Relation.ReflTransGen (ProperStep G) σ σ' ∧
        (∀ w, w ∉ S → w ∉ B → σ' w = σ w) ∧
        (∀ w ∈ B, σ' w = g w) ∧
        MarkovMixing.IsProperColoring G σ' := by
    intro g hg
    induction hg with
    | refl => exact ⟨σ, Relation.ReflTransGen.refl, fun _ _ _ => rfl, fun _ _ => rfl, hσ⟩
    | @tail g₁ g₂ _ hstep ihg =>
      obtain ⟨curr, hreach, hkeep, hagB, hcurr⟩ := ihg
      cases hstep with
      | @step u c huB hprop =>
        have hfreeB : ∀ w ∈ B, G.Adj u w → curr w ≠ c := fun w hwB hadj => by
          have hwu : w ≠ u := (G.ne_of_adj hadj).symm
          rw [hagB w hwB]
          have h := hprop u huB w hwB hadj
          rw [Function.update_self, Function.update_of_ne hwu] at h
          exact h.symm
        obtain ⟨curr', hreach', hkeep', hcu, hcurr'⟩ :=
          recolor_vertex_in_block G S hdegS hB huB c (S.filter fun s => G.Adj u s ∧ curr s = c).card
            curr rfl hcurr hfreeB
        refine ⟨curr', hreach.trans hreach', fun w hwS hwB => ?_, fun w hwB => ?_, hcurr'⟩
        · have hwu : w ≠ u := fun h => hwB (h ▸ huB)
          rw [hkeep' w hwS hwu, hkeep w hwS hwB]
        · by_cases hwu : w = u
          · subst hwu; rw [hcu, Function.update_self]
          · rw [hkeep' w (mem_blocks_not_mem_S G S hB hwB) hwu, Function.update_of_ne hwu, hagB w hwB]
  obtain ⟨σ', hreach, hkeep, hagB, hσ'⟩ := hlift f₁ hchain
  refine ⟨σ', hreach, hkeep, fun w hwB => ?_, hσ'⟩
  rw [hagB w hwB]; simp [f₁, hwB]

private lemma properReachable_match_S {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hdegS : ∀ s ∈ S, G.degree s + 2 ≤ q) (τ : Fin n → Fin q) (hτ : MarkovMixing.IsProperColoring G τ) :
    ∀ (k : ℕ) (σ : Fin n → Fin q), (S.filter fun s => σ s ≠ τ s).card ≤ k →
      MarkovMixing.IsProperColoring G σ → (∀ w, w ∉ S → σ w = τ w) →
      Relation.ReflTransGen (ProperStep G) σ τ := by
  intro k
  induction k with
  | zero =>
    intro σ hk _ hVS
    have hk0 : (S.filter fun s => σ s ≠ τ s).card = 0 := Nat.le_zero.mp hk
    rw [card_eq_zero, filter_eq_empty_iff] at hk0
    have : σ = τ := funext fun w => by
      by_cases hw : w ∈ S
      · by_contra hne; exact hk0 hw hne
      · exact hVS w hw
    rw [this]
  | succ k ih =>
    intro σ hk hσ hVS
    by_cases h0 : (S.filter fun s => σ s ≠ τ s).card ≤ k
    · exact ih σ h0 hσ hVS
    have hk_eq : (S.filter fun s => σ s ≠ τ s).card = k + 1 := by omega
    have hne : (S.filter fun s => σ s ≠ τ s).Nonempty := card_pos.mp (by omega)
    rcases hne with ⟨s₀, hs₀⟩
    rw [mem_filter] at hs₀
    have hclear : ∀ (m : ℕ) (curr : Fin n → Fin q),
        (S.filter fun s => G.Adj s₀ s ∧ curr s = τ s₀).card = m →
        MarkovMixing.IsProperColoring G curr →
        (∀ w, w ∉ S → curr w = τ w) →
        (S.filter fun s => curr s ≠ τ s).card ≤ k + 1 →
        curr s₀ ≠ τ s₀ →
        ∃ curr' : Fin n → Fin q, Relation.ReflTransGen (ProperStep G) curr curr' ∧
          MarkovMixing.IsProperColoring G curr' ∧ (∀ w, w ∉ S → curr' w = τ w) ∧
          (∀ s ∈ S, G.Adj s₀ s → curr' s ≠ τ s₀) ∧
          (S.filter fun s => curr' s ≠ τ s).card ≤ k + 1 ∧ curr' s₀ ≠ τ s₀ := by
      intro m
      induction m with
      | zero =>
        intro curr hm hcurr hVS' hcard hs₀ne
        rw [card_eq_zero, filter_eq_empty_iff] at hm
        refine ⟨curr, Relation.ReflTransGen.refl, hcurr, hVS', fun s hs hadj => ?_, hcard, hs₀ne⟩
        have := hm hs; push Not at this; exact this hadj
      | succ m ihm =>
        intro curr hm hcurr hVS' hcard hs₀ne
        have hnem : (S.filter fun s => G.Adj s₀ s ∧ curr s = τ s₀).Nonempty := card_pos.mp (by omega)
        rcases hnem with ⟨s, hs⟩
        rw [mem_filter] at hs
        have hss₀ : s ≠ s₀ := (G.ne_of_adj hs.2.1).symm
        have hs_deg := hdegS s hs.1
        let forb := insert (τ s₀) ((G.neighborFinset s).image curr)
        have hforb : forb.card < (univ : Finset (Fin q)).card := by
          have h1 : forb.card ≤ ((G.neighborFinset s).image curr).card + 1 := card_insert_le _ _
          have h2 : ((G.neighborFinset s).image curr).card ≤ (G.neighborFinset s).card := card_image_le
          have h3 : (G.neighborFinset s).card = G.degree s := rfl
          rw [card_fin]; omega
        obtain ⟨c', hc'⟩ := exists_mem_notMem_of_card_lt_card hforb
        rcases hc' with ⟨_, hc'⟩
        rw [mem_insert, mem_image] at hc'
        push Not at hc'
        let curr₁ := Function.update curr s c'
        have hcurr₁ : MarkovMixing.IsProperColoring G curr₁ := fun a b hadj => by
          by_cases has : a = s
          · subst has
            have hbs : b ≠ a := (G.ne_of_adj hadj).symm
            dsimp only [curr₁]
            rw [Function.update_self, Function.update_of_ne hbs]
            exact fun heq => hc'.2 b ((G.mem_neighborFinset a b).mpr hadj) heq.symm
          · by_cases hbs : b = s
            · subst hbs
              dsimp only [curr₁]
              rw [Function.update_self, Function.update_of_ne has]
              exact fun heq => hc'.2 a ((G.mem_neighborFinset b a).mpr hadj.symm) heq
            · dsimp only [curr₁]
              rw [Function.update_of_ne has, Function.update_of_ne hbs]
              exact hcurr a b hadj
        have hm₁ : (S.filter fun s' => G.Adj s₀ s' ∧ curr₁ s' = τ s₀).card = m := by
          have hfilt : S.filter (fun s' => G.Adj s₀ s' ∧ curr₁ s' = τ s₀) =
              (S.filter fun s' => G.Adj s₀ s' ∧ curr s' = τ s₀).erase s := by
            ext s'
            simp only [mem_filter, mem_erase, curr₁]
            constructor
            · rintro ⟨hs', hadj, hcol⟩
              by_cases hss' : s' = s
              · subst hss'; simp only [Function.update_self] at hcol; exact False.elim (hc'.1 hcol)
              · rw [Function.update_of_ne hss'] at hcol; exact ⟨hss', hs', hadj, hcol⟩
            · rintro ⟨hss', hs', hadj, hcol⟩
              rw [Function.update_of_ne hss']; exact ⟨hs', hadj, hcol⟩
          rw [hfilt, card_erase_of_mem (mem_filter.mpr hs), hm]; simp
        have hVS₁ : ∀ w, w ∉ S → curr₁ w = τ w := fun w hw => by
          have hws : w ≠ s := fun h => hw (h ▸ hs.1)
          dsimp only [curr₁]
          rw [Function.update_of_ne hws, hVS' w hw]
        have hcard₁ : (S.filter fun s' => curr₁ s' ≠ τ s').card ≤ k + 1 := by
          have hsub : S.filter (fun s' => curr₁ s' ≠ τ s') ⊆ S.filter (fun s' => curr s' ≠ τ s') := by
            intro s' hs'
            rw [mem_filter] at hs' ⊢
            by_cases hss' : s' = s
            · subst hss'
              refine ⟨hs'.1, ?_⟩
              rw [hs.2.2]
              exact hτ s₀ s' hs.2.1
            · simp only [curr₁, Function.update_of_ne hss'] at hs'
              exact hs'
          exact le_trans (card_le_card hsub) hcard
        have hs₀ne₁ : curr₁ s₀ ≠ τ s₀ := by
          dsimp only [curr₁]
          rw [Function.update_of_ne hss₀.symm]; exact hs₀ne
        obtain ⟨curr', hreach, hcurr', hVS', hfree, hcard', hs₀ne'⟩ :=
          ihm curr₁ hm₁ hcurr₁ hVS₁ hcard₁ hs₀ne₁
        exact ⟨curr', Relation.ReflTransGen.head ⟨s, c', rfl, hcurr₁⟩ hreach,
          hcurr', hVS', hfree, hcard', hs₀ne'⟩
    obtain ⟨curr', hreach, hcurr', hVS', hfree, hcard', hs₀ne'⟩ :=
      hclear (S.filter fun s => G.Adj s₀ s ∧ σ s = τ s₀).card σ rfl hσ hVS hk_eq.le hs₀.2
    let curr_next := Function.update curr' s₀ (τ s₀)
    have hcurr_next : MarkovMixing.IsProperColoring G curr_next := fun a b hadj => by
      by_cases has : a = s₀
      · subst has
        have hbs : b ≠ a := (G.ne_of_adj hadj).symm
        dsimp only [curr_next]
        rw [Function.update_self, Function.update_of_ne hbs]
        by_cases hbS : b ∈ S
        · exact (hfree b hbS hadj).symm
        · rw [hVS' b hbS]; exact hτ a b hadj
      · by_cases hbs : b = s₀
        · subst hbs
          dsimp only [curr_next]
          rw [Function.update_self, Function.update_of_ne has]
          by_cases haS : a ∈ S
          · exact hfree a haS hadj.symm
          · rw [hVS' a haS]; exact hτ a b hadj
        · dsimp only [curr_next]
          rw [Function.update_of_ne has, Function.update_of_ne hbs]
          exact hcurr' a b hadj
    have hk_next : (S.filter fun s => curr_next s ≠ τ s).card ≤ k := by
      have hsub : S.filter (fun s => curr_next s ≠ τ s) ⊆
          (S.filter fun s => curr' s ≠ τ s).erase s₀ := by
        intro s hs
        rw [mem_filter] at hs
        rw [mem_erase]
        by_cases hss₀ : s = s₀
        · subst hss₀; simp [curr_next] at hs
        · simp only [curr_next, Function.update_of_ne hss₀] at hs
          exact ⟨hss₀, mem_filter.mpr hs⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hs₀.1, hs₀ne'⟩)] at hle
      omega
    have hVS_next : ∀ w, w ∉ S → curr_next w = τ w := fun w hw => by
      have hws : w ≠ s₀ := fun h => hw (h ▸ hs₀.1)
      dsimp only [curr_next]
      rw [Function.update_of_ne hws, hVS' w hw]
    have hrest := ih curr_next hk_next hcurr_next hVS_next
    exact hreach.trans (Relation.ReflTransGen.head ⟨s₀, τ s₀, rfl, hcurr_next⟩ hrest)

private lemma properReachable_all {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hq : 4 ≤ q) (hdegS : ∀ s ∈ S, G.degree s + 2 ≤ q)
    (hTU : ∀ B ∈ blocks G S, IsTreeOrUnicyclic G B)
    (σ τ : Fin n → Fin q) (hσ : MarkovMixing.IsProperColoring G σ) (hτ : MarkovMixing.IsProperColoring G τ) :
    Relation.ReflTransGen (ProperStep G) σ τ := by
  have hmatch_blocks : ∀ (Bs : Finset (Fin n → Fin q)), False → True := fun _ _ => trivial
  have hmatch_Bs : ∀ (Bs : Finset (Finset (Fin n))), Bs ⊆ blocks G S →
      ∃ σ₁ : Fin n → Fin q, Relation.ReflTransGen (ProperStep G) σ σ₁ ∧
        (∀ B ∈ Bs, ∀ w ∈ B, σ₁ w = τ w) ∧
        (∀ w, w ∉ S → (∀ B ∈ Bs, w ∉ B) → σ₁ w = σ w) ∧
        MarkovMixing.IsProperColoring G σ₁ := by
    intro Bs
    induction Bs using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨σ, Relation.ReflTransGen.refl, fun _ h => by simp at h, fun _ _ _ => rfl, hσ⟩
    | @insert B Bs hB_not ih =>
      intro hsub
      have hBs : Bs ⊆ blocks G S := Subset.trans (subset_insert B Bs) hsub
      have hB : B ∈ blocks G S := hsub (mem_insert_self B Bs)
      obtain ⟨σ₁, hreach₁, hag₁, hkeep₁, hσ₁⟩ := ih hBs
      obtain ⟨σ₂, hreach₂, hkeep₂, hag₂, hσ₂⟩ :=
        properReachable_match_block G S hq hdegS hB (hTU B hB) σ₁ τ hσ₁ hτ
      refine ⟨σ₂, hreach₁.trans hreach₂, fun B' hB' w hw => ?_, fun w hwS hno => ?_, hσ₂⟩
      · rw [mem_insert] at hB'
        rcases hB' with rfl | hB'
        · exact hag₂ w hw
        · have hwB : w ∉ B := by
            intro hwB
            rw [blocks, mem_image] at hB
            have hB'_mem : B' ∈ blocks G S := hBs hB'
            rw [blocks, mem_image] at hB'_mem
            rcases hB with ⟨v₁, _, rfl⟩
            rcases hB'_mem with ⟨v₂, _, rfl⟩
            have heq := (blockOf_eq_of_mem G S hwB).symm.trans (blockOf_eq_of_mem G S hw)
            exact hB_not (heq ▸ hB')
          rw [hkeep₂ w (mem_blocks_not_mem_S G S (hBs hB') hw) hwB]
          exact hag₁ B' hB' w hw
      · have hwB : w ∉ B := hno B (mem_insert_self B Bs)
        rw [hkeep₂ w hwS hwB, hkeep₁ w hwS (fun B' hB' => hno B' (mem_insert_of_mem hB'))]
  obtain ⟨σ₁, hreach₁, hag₁, _, hσ₁⟩ := hmatch_Bs (blocks G S) Subset.rfl
  have hVS : ∀ w, w ∉ S → σ₁ w = τ w := fun w hwS =>
    hag₁ (blockOf G S w) (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hwS⟩, rfl⟩) w (blockOf_self G S hwS)
  exact hreach₁.trans (properReachable_match_S G S hdegS τ hτ (S.filter fun s => σ₁ s ≠ τ s).card σ₁ le_rfl hσ₁ hVS)

private lemma exists_proper_coloring {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hq : 4 ≤ q) (hdegS : ∀ s ∈ S, G.degree s + 2 ≤ q)
    (hTU : ∀ B ∈ blocks G S, IsTreeOrUnicyclic G B) :
    Nonempty {σ : Fin n → Fin q // MarkovMixing.IsProperColoring G σ} := by
  have hcolB : ∀ B ∈ blocks G S, ∃ f : Fin n → Fin q, IsProperOn G B f := fun B hB =>
    exists_properOn G hq (hTU B hB) B.card B rfl Subset.rfl
  choose fB hfB using hcolB
  let fVS : Fin n → Fin q := fun w =>
    if hw : w ∈ S then ⟨0, by omega⟩
    else fB (blockOf G S w) (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩, rfl⟩) w
  have hfVS : IsProperOn G (univ \ S) fVS := by
    intro a ha b hb hadj
    rw [mem_sdiff] at ha hb
    have hBa : blockOf G S a ∈ blocks G S :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ha.2⟩, rfl⟩
    have hba_mem : b ∈ blockOf G S a := blockOf_adj_mem G S ha.2 hb.2 hadj
    have hBb_eq : blockOf G S b = blockOf G S a := blockOf_eq_of_mem G S hba_mem
    simp only [fVS, dif_neg ha.2, dif_neg hb.2]
    have ha_mem : a ∈ blockOf G S a := blockOf_self G S ha.2
    have hprop := hfB (blockOf G S a) hBa a ha_mem b hba_mem hadj
    simpa [hBb_eq] using hprop
  have hext : ∀ (k : ℕ) (T : Finset (Fin n)), T.card = k → T ⊆ S →
      ∃ σ : Fin n → Fin q, IsProperOn G ((univ \ S) ∪ T) σ := by
    intro k
    induction k with
    | zero =>
      intro T hTk _
      rw [card_eq_zero] at hTk; subst hTk
      exact ⟨fVS, by simpa using hfVS⟩
    | succ k ih =>
      intro T hTk hTS
      have hne : T.Nonempty := card_pos.mp (by omega)
      rcases hne with ⟨s, hs⟩
      let T' := T.erase s
      have hT'k : T'.card = k := by rw [card_erase_of_mem hs, hTk]; simp
      have hT'S : T' ⊆ S := Subset.trans (erase_subset _ _) hTS
      obtain ⟨σ, hσ⟩ := ih T' hT'k hT'S
      have hs_deg := hdegS s (hTS hs)
      let forb := (G.neighborFinset s).image σ
      have hforb : forb.card < (univ : Finset (Fin q)).card := by
        have h1 : forb.card ≤ (G.neighborFinset s).card := card_image_le
        have h2 : (G.neighborFinset s).card = G.degree s := rfl
        rw [card_fin]; omega
      obtain ⟨c, hc⟩ := exists_mem_notMem_of_card_lt_card hforb
      rcases hc with ⟨_, hc⟩
      rw [mem_image] at hc
      refine ⟨Function.update σ s c, fun a ha b hb hadj => ?_⟩
      by_cases has : a = s
      · subst has
        have hbs : b ≠ a := (G.ne_of_adj hadj).symm
        rw [Function.update_self, Function.update_of_ne hbs]
        intro heq; apply hc
        exact ⟨b, (G.mem_neighborFinset a b).mpr hadj, heq.symm⟩
      · by_cases hbs : b = s
        · subst hbs
          rw [Function.update_self, Function.update_of_ne has]
          intro heq; apply hc
          exact ⟨a, (G.mem_neighborFinset b a).mpr hadj.symm, heq⟩
        · rw [Function.update_of_ne has, Function.update_of_ne hbs]
          have ha' : a ∈ (univ \ S) ∪ T' := by
            rw [mem_union] at ha ⊢
            rcases ha with ha | ha
            · exact Or.inl ha
            · exact Or.inr (mem_erase.mpr ⟨has, ha⟩)
          have hb' : b ∈ (univ \ S) ∪ T' := by
            rw [mem_union] at hb ⊢
            rcases hb with hb | hb
            · exact Or.inl hb
            · exact Or.inr (mem_erase.mpr ⟨hbs, hb⟩)
          exact hσ a ha' b hb' hadj
  obtain ⟨σ, hσ⟩ := hext S.card S rfl Subset.rfl
  exact ⟨⟨σ, fun a b hadj => hσ a (by simp) b (by simp) hadj⟩⟩

private lemma innerPi_condExp_eq_double_sum_59 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      ∑ x : V → Fin q, ∑ y : V → Fin q,
        if ∀ w ∈ Λ, y w = x w then
          f x * g y * μ x * μ y /
            ∑ z ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w), μ z
        else 0 := by
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  set F := univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w)
  set Z := ∑ z ∈ F, μ z
  by_cases hZ : Z = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ F := by simp [F]
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx, Z]
  · have hsplit : (∑ y : V → Fin q, if ∀ w ∈ Λ, y w = x w then
        f x * g y * μ x * μ y / Z else 0) =
        ∑ y ∈ F, f x * g y * μ x * μ y / Z := by
      rw [← sum_filter]
    rw [hsplit]
    have hpull : (∑ y ∈ F, f x * g y * μ x * μ y / Z) =
        (f x * μ x) * ((∑ y ∈ F, μ y * g y) / Z) := by
      have : ∀ y ∈ F, f x * g y * μ x * μ y / Z = (f x * μ x / Z) * (μ y * g y) := by
        intro y _; ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [hpull]
    simp only [SpinGirth5.condExp, F, Z]
    ring

private lemma innerPi_condExp_symm_59 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g := by
  have hswap : MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g =
      MarkovMixing.innerPi μ g (SpinGirth5.condExp μ Λ f) := by
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  rw [hswap, innerPi_condExp_eq_double_sum_59 μ hμ Λ f g, innerPi_condExp_eq_double_sum_59 μ hμ Λ g f, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hxy : ∀ w ∈ Λ, y w = x w
  · have hyx : ∀ w ∈ Λ, x w = y w := fun w hw => (hxy w hw).symm
    have hfilt : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) =
        univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = x w := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hyx w hw)⟩
    rw [if_pos hxy, if_pos hyx, hfilt]
    ring
  · have hyx : ¬ ∀ w ∈ Λ, x w = y w := fun h => hxy fun w hw => (h w hw).symm
    rw [if_neg hxy, if_neg hyx]

private lemma condExp_condExp_self_59 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ)
    {x : V → Fin q} (hx : 0 < μ x) :
    SpinGirth5.condExp μ Λ (SpinGirth5.condExp μ Λ f) x = SpinGirth5.condExp μ Λ f x := by
  set F := univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w)
  set Z := ∑ y ∈ F, μ y
  have hZ : Z ≠ 0 := by
    have hxF : x ∈ F := by simp [F]
    linarith [single_le_sum (fun z _ => hμ z) hxF]
  have hfilt : ∀ y ∈ F, SpinGirth5.condExp μ Λ f y = SpinGirth5.condExp μ Λ f x := by
    intro y hy; rw [mem_filter] at hy
    have hfe : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) = F := by
      ext z; simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hy.2 w hw), fun hz w hw => (hz w hw).trans (hy.2 w hw).symm⟩
    dsimp only [SpinGirth5.condExp]; rw [hfe]
  have hnum : (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) = Z * SpinGirth5.condExp μ Λ f x := by
    calc (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y)
        = ∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f x := sum_congr rfl fun y hy => by rw [hfilt y hy]
      _ = Z * SpinGirth5.condExp μ Λ f x := by rw [← sum_mul]
  dsimp only [SpinGirth5.condExp]
  show (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) / Z = (∑ y ∈ F, μ y * f y) / Z
  rw [hnum, mul_div_cancel_left₀ _ hZ]
  rfl

private lemma innerPi_sub_condExp_one_59 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (fun x => f x - SpinGirth5.condExp μ Λ f x) =
      ∑ x : V → Fin q, (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x := by
  have h0 : MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f)
      (fun x => f x - SpinGirth5.condExp μ Λ f x) = 0 := by
    have hsplit : MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f)
        (fun x => f x - SpinGirth5.condExp μ Λ f x) =
        MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) f -
          MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) (SpinGirth5.condExp μ Λ f) := by
      simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => by ring
    rw [hsplit, innerPi_condExp_symm_59 μ hμ Λ]
    simp only [MarkovMixing.innerPi, sub_eq_zero]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < μ x
    · rw [condExp_condExp_self_59 μ hμ Λ f hx]
    · have h0' : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
      simp [h0']
  have hdiff : MarkovMixing.innerPi μ f (fun x => f x - SpinGirth5.condExp μ Λ f x) -
      ∑ x : V → Fin q, (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) (fun x => f x - SpinGirth5.condExp μ Λ f x) := by
    simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  linarith

private lemma condExp_eq_of_fiber {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (f : (V → Fin q) → ℝ)
    {a b : V → Fin q} (hab : ∀ w ∈ Λ, b w = a w) :
    SpinGirth5.condExp μ Λ f b = SpinGirth5.condExp μ Λ f a := by
  have hfe : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = b w) =
      univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = a w := by
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz w hw => (hz w hw).trans (hab w hw), fun hz w hw => (hz w hw).trans (hab w hw).symm⟩
  dsimp only [SpinGirth5.condExp]; rw [hfe]

private lemma irreducible_of_properReachable {n q : ℕ} (G : SimpleGraph (Fin n))
    (P : Matrix {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c}
      {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} ℝ)
    (hnonneg : ∀ a b, 0 ≤ P a b)
    (hpos : ∀ {a b : {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c}},
      ProperStep G a.1 b.1 → 0 < P a b)
    (hreach_all : ∀ x y : {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c},
      Relation.ReflTransGen (ProperStep G) x.1 y.1) :
    MarkovMixing.Irreducible P := by
  have hpow_nn : ∀ t a b, 0 ≤ (P ^ t) a b := by
    intro t
    induction t with
    | zero => intro a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ t iht =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (iht a z) (hnonneg z b)
  intro x y
  have hind : ∀ {σ₁ σ₂ : Fin n → Fin q}, Relation.ReflTransGen (ProperStep G) σ₁ σ₂ →
      ∀ (h₁ : MarkovMixing.IsProperColoring G σ₁) (h₂ : MarkovMixing.IsProperColoring G σ₂),
      ∃ t : ℕ, 0 < (P ^ t) ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ := by
    intro σ₁ σ₂ hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => intro h₁ h₂; exact ⟨0, by simp⟩
    | @head a b hstep _ ih =>
      intro ha hc
      have hb : MarkovMixing.IsProperColoring G b := by
        rcases hstep with ⟨_, _, _, h⟩; exact h
      obtain ⟨t, ht⟩ := ih hb hc
      refine ⟨t + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos (hpos hstep) ht) (single_le_sum
        (fun (z : {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c}) _ =>
          mul_nonneg (hnonneg ⟨a, ha⟩ z) (hpow_nn t z ⟨σ₂, hc⟩))
        (mem_univ (⟨b, hb⟩ : {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c})))
  exact hind (hreach_all x y) x.2 y.2

theorem lemma_5_9 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S) (hΔ : 2 ≤ deltaBar d η)
    (hq : ⌊deltaBar d η⌋₊ + 2 ≤ q) :
    Nonempty {σ : Fin n → Fin q // MarkovMixing.IsProperColoring G σ} ∧
      MarkovMixing.Irreducible (MarkovMixing.coloringGlauber G q) ∧
      MarkovMixing.Irreducible (blockChain G q S) ∧
      KernelOnlyConstants (MarkovMixing.properColoringDist G q) (SpinGirth5.lapSum (MarkovMixing.properColoringDist G q) univ) ∧
      KernelOnlyConstants (MarkovMixing.properColoringDist G q) (blockGen G q S) := by
  have _ := hη; have _ := hη2; have _ := hC
  have hq4 : 4 ≤ q := by
    have hfl : 2 ≤ ⌊deltaBar d η⌋₊ := Nat.le_floor hΔ
    omega
  have hdegS : ∀ s ∈ S, G.degree s + 2 ≤ q := fun s hs => by
    have hle : (G.degree s : ℝ) ≤ deltaBar d η :=
      deg_le_deltaBar_of_globalBreakpoint G hd hA hα (hS.2.1 hs)
    have hnat : G.degree s ≤ ⌊deltaBar d η⌋₊ := Nat.le_floor hle
    omega
  have hTU : ∀ B ∈ blocks G S, IsTreeOrUnicyclic G B := hS.2.2.1
  have hne := exists_proper_coloring G S hq4 hdegS hTU
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · -- Irreducible (coloringGlauber G q)
    refine irreducible_of_properReachable G (MarkovMixing.coloringGlauber G q) ?_ ?_
      (fun x y => properReachable_all G S hq4 hdegS hTU x.1 y.1 x.2 y.2)
    · intro a b
      dsimp only [MarkovMixing.coloringGlauber, MarkovMixing.subChain, MarkovMixing.glauber]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun u _ => ?_)
      split_ifs
      · exact div_nonneg (properColoringDist_nonneg G b.1)
          (sum_nonneg fun z _ => properColoringDist_nonneg G z)
      · rfl
    · intro a b ⟨v, c, hbc, _⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Fin.pos v)
      dsimp only [MarkovMixing.coloringGlauber, MarkovMixing.subChain, MarkovMixing.glauber]
      rw [Fintype.card_fin]
      refine mul_pos (inv_pos.mpr hn_pos) ?_
      refine sum_pos' (fun u _ => ?_) ⟨v, mem_univ v, ?_⟩
      · split_ifs
        · exact div_nonneg (properColoringDist_nonneg G b.1)
            (sum_nonneg fun z _ => properColoringDist_nonneg G z)
        · rfl
      · have hag : ∀ w : Fin n, w ≠ v → b.1 w = a.1 w := fun w hw => by
          rw [hbc, Function.update_of_ne hw]
        rw [if_pos hag]
        have hbpos : 0 < MarkovMixing.properColoringDist G q b.1 :=
          (properColoringDist_pos_iff G b.1).mpr b.2
        have hden_pos : 0 < ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w : Fin n, w ≠ v → z w = a.1 w),
            MarkovMixing.properColoringDist G q z := by
          have hb_mem : b.1 ∈ univ.filter (fun z : Fin n → Fin q => ∀ w : Fin n, w ≠ v → z w = a.1 w) :=
            mem_filter.mpr ⟨mem_univ _, hag⟩
          exact lt_of_lt_of_le hbpos
            (single_le_sum (fun z _ => properColoringDist_nonneg G z) hb_mem)
        convert div_pos hbpos hden_pos using 2
        exact congr_arg (Finset.sum · _) (Finset.filter_congr_decidable _ _ _)
  · -- Irreducible (blockChain G q S)
    refine irreducible_of_properReachable G (blockChain G q S) ?_ ?_
      (fun x y => properReachable_all G S hq4 hdegS hTU x.1 y.1 x.2 y.2)
    · intro a b
      dsimp only [blockChain, MarkovMixing.subChain, Matrix.smul_apply, smul_eq_mul,
        Matrix.add_apply]
      rw [Matrix.sum_apply, Matrix.sum_apply]
      have hhb_nn : ∀ U : Finset (Fin n), 0 ≤ heatBathMatrix (MarkovMixing.properColoringDist G q) U a.1 b.1 := by
        intro U; dsimp only [heatBathMatrix]; split_ifs
        · exact div_nonneg (properColoringDist_nonneg G b.1)
            (sum_nonneg fun z _ => properColoringDist_nonneg G z)
        · rfl
      refine mul_nonneg (inv_nonneg.mpr (by positivity))
        (add_nonneg (sum_nonneg fun s _ => hhb_nn {s}) (sum_nonneg fun B _ => hhb_nn B))
    · intro a b ⟨v, c, hbc, _⟩
      have hlen_pos : 0 < (S.card : ℝ) + ((blocks G S).card : ℝ) := by
        by_cases hvS : v ∈ S
        · have : 0 < S.card := card_pos.mpr ⟨v, hvS⟩
          positivity
        · have hB_mem : blockOf G S v ∈ blocks G S :=
            mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hvS⟩, rfl⟩
          have : 0 < (blocks G S).card := card_pos.mpr ⟨_, hB_mem⟩
          positivity
      dsimp only [blockChain, MarkovMixing.subChain, Matrix.smul_apply, smul_eq_mul,
        Matrix.add_apply]
      refine mul_pos (inv_pos.mpr hlen_pos) ?_
      have hhb_nn : ∀ U : Finset (Fin n), 0 ≤ heatBathMatrix (MarkovMixing.properColoringDist G q) U a.1 b.1 := by
        intro U
        dsimp only [heatBathMatrix]
        split_ifs
        · exact div_nonneg (properColoringDist_nonneg G b.1)
            (sum_nonneg fun z _ => properColoringDist_nonneg G z)
        · rfl
      have hbpos : 0 < MarkovMixing.properColoringDist G q b.1 :=
        (properColoringDist_pos_iff G b.1).mpr b.2
      rw [Matrix.sum_apply, Matrix.sum_apply]
      by_cases hvS : v ∈ S
      · have hterm : 0 < heatBathMatrix (MarkovMixing.properColoringDist G q) {v} a.1 b.1 := by
          dsimp only [heatBathMatrix]
          have hag : ∀ w, w ∉ ({v} : Finset (Fin n)) → b.1 w = a.1 w := fun w hw => by
            rw [hbc, Function.update_of_ne (by simpa using hw)]
          rw [if_pos hag]
          have hden : 0 < ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w, w ∉ ({v} : Finset (Fin n)) → z w = a.1 w),
              MarkovMixing.properColoringDist G q z :=
            lt_of_lt_of_le hbpos (single_le_sum (fun z _ => properColoringDist_nonneg G z)
              (mem_filter.mpr ⟨mem_univ _, hag⟩))
          convert div_pos hbpos hden using 2
        have h1 : 0 < ∑ s ∈ S, heatBathMatrix (MarkovMixing.properColoringDist G q) {s} a.1 b.1 :=
          lt_of_lt_of_le hterm (single_le_sum (fun s _ => hhb_nn {s}) hvS)
        have h2 : 0 ≤ ∑ B ∈ blocks G S, heatBathMatrix (MarkovMixing.properColoringDist G q) B a.1 b.1 :=
          sum_nonneg fun B _ => hhb_nn B
        linarith
      · have hB_mem : blockOf G S v ∈ blocks G S :=
          mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hvS⟩, rfl⟩
        have hvB : v ∈ blockOf G S v := blockOf_self G S hvS
        have hterm : 0 < heatBathMatrix (MarkovMixing.properColoringDist G q) (blockOf G S v) a.1 b.1 := by
          dsimp only [heatBathMatrix]
          have hag : ∀ w, w ∉ blockOf G S v → b.1 w = a.1 w := fun w hw => by
            have hwv : w ≠ v := fun h => hw (h ▸ hvB)
            rw [hbc, Function.update_of_ne hwv]
          rw [if_pos hag]
          have hden : 0 < ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w, w ∉ blockOf G S v → z w = a.1 w),
              MarkovMixing.properColoringDist G q z :=
            lt_of_lt_of_le hbpos (single_le_sum (fun z _ => properColoringDist_nonneg G z)
              (mem_filter.mpr ⟨mem_univ _, hag⟩))
          convert div_pos hbpos hden using 2
        have h1 : 0 ≤ ∑ s ∈ S, heatBathMatrix (MarkovMixing.properColoringDist G q) {s} a.1 b.1 :=
          sum_nonneg fun s _ => hhb_nn {s}
        have h2 : 0 < ∑ B ∈ blocks G S, heatBathMatrix (MarkovMixing.properColoringDist G q) B a.1 b.1 :=
          lt_of_lt_of_le hterm (single_le_sum (fun B _ => hhb_nn B) hB_mem)
        linarith
  · -- KernelOnlyConstants μ (lapSum μ univ)
    intro f hf
    set μ := MarkovMixing.properColoringDist G q
    have hμ := properColoringDist_nonneg (q := q) G
    rcases hne with ⟨x₀⟩
    refine ⟨f x₀.1, fun x hx => ?_⟩
    have hproper_x : MarkovMixing.IsProperColoring G x := (properColoringDist_pos_iff G x).mp hx
    have hinner0 : MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) = 0 := by
      rw [MarkovMixing.innerPi]
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : 0 < μ y
      · simp [hf y hy]
      · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ y)
        simp [hy0]
    have hdir : ∀ v : Fin n, ∀ a b : Fin n → Fin q,
        0 < μ a → 0 < μ b → (∀ w, w ≠ v → b w = a w) → f a = f b := by
      intro v a b ha hb hag
      have hterm0 : ∑ u : Fin n, ∑ y : Fin n → Fin q,
          (f y - SpinGirth5.condExp μ (univ.erase u) f y) ^ 2 * μ y = 0 := by
        have hlap : MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) =
            ∑ u : Fin n, ∑ y : Fin n → Fin q,
              (f y - SpinGirth5.condExp μ (univ.erase u) f y) ^ 2 * μ y := by
          simp only [MarkovMixing.innerPi, SpinGirth5.lapSum]
          have hx' : ∀ y, f y * (∑ u : Fin n, SpinGirth5.singleLap μ u f y) * μ y =
              ∑ u : Fin n, f y * SpinGirth5.singleLap μ u f y * μ y := fun y => by
            simp_rw [mul_sum, sum_mul]
          rw [sum_congr rfl fun y _ => hx' y, sum_comm]
          refine sum_congr rfl fun u _ => ?_
          exact innerPi_sub_condExp_one_59 μ hμ (univ.erase u) f
        linarith
      have hsum_nn : ∀ u : Fin n, 0 ≤ ∑ y : Fin n → Fin q,
          (f y - SpinGirth5.condExp μ (univ.erase u) f y) ^ 2 * μ y :=
        fun u => sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hμ y)
      have hv0 : (∑ y : Fin n → Fin q,
          (f y - SpinGirth5.condExp μ (univ.erase v) f y) ^ 2 * μ y) = 0 :=
        le_antisymm (le_trans (single_le_sum (fun u _ => hsum_nn u) (mem_univ v)) hterm0.le) (hsum_nn v)
      have hpt : ∀ y, 0 < μ y → f y = SpinGirth5.condExp μ (univ.erase v) f y := by
        intro y hy
        have hle := single_le_sum (f := fun z => (f z - SpinGirth5.condExp μ (univ.erase v) f z) ^ 2 * μ z)
          (fun z _ => mul_nonneg (sq_nonneg _) (hμ z)) (mem_univ y)
        have hnn := mul_nonneg (sq_nonneg (f y - SpinGirth5.condExp μ (univ.erase v) f y)) (hμ y)
        have h0 : (f y - SpinGirth5.condExp μ (univ.erase v) f y) ^ 2 * μ y = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
        · linarith
      rw [hpt a ha, hpt b hb, condExp_eq_of_fiber μ (univ.erase v) f (fun w hw => hag w (mem_erase.mp hw).1)]
    have hreach := properReachable_all G S hq4 hdegS hTU x x₀.1 hproper_x x₀.2
    have hind : ∀ {σ₁ σ₂ : Fin n → Fin q}, Relation.ReflTransGen (ProperStep G) σ₁ σ₂ →
        0 < μ σ₁ → f σ₁ = f σ₂ := by
      intro σ₁ σ₂ hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; rfl
      | @head a b hstep hrest ih =>
        intro ha
        rcases hstep with ⟨v, col, hbc, hproper_b⟩
        have hb : 0 < μ b := (properColoringDist_pos_iff G b).mpr hproper_b
        exact (hdir v a b ha hb fun w hw => by rw [hbc, Function.update_of_ne hw]).trans (ih hb)
    exact hind hreach hx
  · -- KernelOnlyConstants μ (blockGen G q S)
    intro f hf
    set μ := MarkovMixing.properColoringDist G q
    have hμ := properColoringDist_nonneg (q := q) G
    rcases hne with ⟨x₀⟩
    refine ⟨f x₀.1, fun x hx => ?_⟩
    have hproper_x : MarkovMixing.IsProperColoring G x := (properColoringDist_pos_iff G x).mp hx
    have hinner0 : MarkovMixing.innerPi μ f (blockGen G q S f) = 0 := by
      rw [MarkovMixing.innerPi]
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : 0 < μ y
      · simp [hf y hy]
      · have hy0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ y)
        simp [hy0]
    have hbg_eq : MarkovMixing.innerPi μ f (blockGen G q S f) =
        ∑ s ∈ S, ∑ y : Fin n → Fin q, (f y - SpinGirth5.condExp μ (univ.erase s) f y) ^ 2 * μ y +
        ∑ B ∈ blocks G S, ∑ y : Fin n → Fin q, (f y - SpinGirth5.condExp μ (univ \ B) f y) ^ 2 * μ y := by
      simp only [MarkovMixing.innerPi, blockGen]
      have hx' : ∀ y, f y * (∑ s ∈ S, SpinGirth5.singleLap μ s f y + ∑ B ∈ blocks G S, blockLap μ B f y) * μ y =
          (∑ s ∈ S, f y * SpinGirth5.singleLap μ s f y * μ y) +
            (∑ B ∈ blocks G S, f y * blockLap μ B f y * μ y) := fun y => by
        rw [mul_add, add_mul]; simp_rw [mul_sum, sum_mul]
      rw [sum_congr rfl fun y _ => hx' y, sum_add_distrib]
      congr 1
      · rw [sum_comm]
        exact sum_congr rfl fun s _ => innerPi_sub_condExp_one_59 μ hμ (univ.erase s) f
      · rw [sum_comm]
        exact sum_congr rfl fun B _ => innerPi_sub_condExp_one_59 μ hμ (univ \ B) f
    rw [hbg_eq] at hinner0
    have hS_nn : ∀ s ∈ S, 0 ≤ ∑ y, (f y - SpinGirth5.condExp μ (univ.erase s) f y) ^ 2 * μ y :=
      fun _ _ => sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hμ y)
    have hB_nn : ∀ B ∈ blocks G S, 0 ≤ ∑ y, (f y - SpinGirth5.condExp μ (univ \ B) f y) ^ 2 * μ y :=
      fun _ _ => sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hμ y)
    have hS_tot : 0 ≤ ∑ s ∈ S, ∑ y, (f y - SpinGirth5.condExp μ (univ.erase s) f y) ^ 2 * μ y :=
      sum_nonneg hS_nn
    have hB_tot : 0 ≤ ∑ B ∈ blocks G S, ∑ y, (f y - SpinGirth5.condExp μ (univ \ B) f y) ^ 2 * μ y :=
      sum_nonneg hB_nn
    have hdir : ∀ v : Fin n, ∀ a b : Fin n → Fin q,
        0 < μ a → 0 < μ b → (∀ w, w ≠ v → b w = a w) → f a = f b := by
      intro v a b ha hb hag
      by_cases hvS : v ∈ S
      · have hs_nn := hS_nn v hvS
        have hs_le := single_le_sum hS_nn hvS
        have hv0 : (∑ y, (f y - SpinGirth5.condExp μ (univ.erase v) f y) ^ 2 * μ y) = 0 := by linarith
        have hpt : ∀ y, 0 < μ y → f y = SpinGirth5.condExp μ (univ.erase v) f y := fun y hy => by
          have hle := single_le_sum (f := fun z => (f z - SpinGirth5.condExp μ (univ.erase v) f z) ^ 2 * μ z)
            (fun z _ => mul_nonneg (sq_nonneg _) (hμ z)) (mem_univ y)
          have hnn := mul_nonneg (sq_nonneg (f y - SpinGirth5.condExp μ (univ.erase v) f y)) (hμ y)
          have h0 : (f y - SpinGirth5.condExp μ (univ.erase v) f y) ^ 2 * μ y = 0 := by linarith
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
          · linarith
        rw [hpt a ha, hpt b hb, condExp_eq_of_fiber μ (univ.erase v) f (fun w hw => hag w (mem_erase.mp hw).1)]
      · have hB_mem : blockOf G S v ∈ blocks G S :=
          mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hvS⟩, rfl⟩
        have hvB : v ∈ blockOf G S v := blockOf_self G S hvS
        have hB_le := single_le_sum hB_nn hB_mem
        have hB_nn' := hB_nn _ hB_mem
        have hv0 : (∑ y, (f y - SpinGirth5.condExp μ (univ \ blockOf G S v) f y) ^ 2 * μ y) = 0 := by linarith
        have hpt : ∀ y, 0 < μ y → f y = SpinGirth5.condExp μ (univ \ blockOf G S v) f y := fun y hy => by
          have hle := single_le_sum (f := fun z => (f z - SpinGirth5.condExp μ (univ \ blockOf G S v) f z) ^ 2 * μ z)
            (fun z _ => mul_nonneg (sq_nonneg _) (hμ z)) (mem_univ y)
          have hnn := mul_nonneg (sq_nonneg (f y - SpinGirth5.condExp μ (univ \ blockOf G S v) f y)) (hμ y)
          have h0 : (f y - SpinGirth5.condExp μ (univ \ blockOf G S v) f y) ^ 2 * μ y = 0 := by linarith
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
          · linarith
        rw [hpt a ha, hpt b hb, condExp_eq_of_fiber μ (univ \ blockOf G S v) f
          (fun w hw => hag w (fun h => (mem_sdiff.mp hw).2 (h ▸ hvB)))]
    have hreach := properReachable_all G S hq4 hdegS hTU x x₀.1 hproper_x x₀.2
    have hind : ∀ {σ₁ σ₂ : Fin n → Fin q}, Relation.ReflTransGen (ProperStep G) σ₁ σ₂ →
        0 < μ σ₁ → f σ₁ = f σ₂ := by
      intro σ₁ σ₂ hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; rfl
      | @head a b hstep hrest ih =>
        intro ha
        rcases hstep with ⟨v, col, hbc, hproper_b⟩
        have hb : 0 < μ b := (properColoringDist_pos_iff G b).mpr hproper_b
        exact (hdir v a b ha hb fun w hw => by rw [hbc, Function.update_of_ne hw]).trans (ih hb)
    exact hind hreach hx

end GnpColoring

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < GnpColoring.alphaW C d)
    (hS : GnpColoring.IsValidPartition G d η A C D S) (hΔ : 2 ≤ GnpColoring.deltaBar d η)
    (hq : ⌊GnpColoring.deltaBar d η⌋₊ + 2 ≤ q) :
    Nonempty {σ : Fin n → Fin q // MarkovMixing.IsProperColoring G σ} ∧
      MarkovMixing.Irreducible (MarkovMixing.coloringGlauber G q) ∧
      MarkovMixing.Irreducible (GnpColoring.blockChain G q S) ∧
      GnpColoring.KernelOnlyConstants (MarkovMixing.properColoringDist G q) (SpinGirth5.lapSum (MarkovMixing.properColoringDist G q) univ) ∧
      GnpColoring.KernelOnlyConstants (MarkovMixing.properColoringDist G q) (GnpColoring.blockGen G q S) :=
  GnpColoring.lemma_5_9 G q d η A C D S hd hη hη2 hA hC hα hS hΔ hq
