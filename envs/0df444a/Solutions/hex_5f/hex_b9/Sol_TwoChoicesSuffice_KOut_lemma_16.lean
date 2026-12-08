-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T22:34:07.21503+00:00
-- url     : https://prove2.me/submissions/4970df4d-b844-46fb-be13-2e49346e188f

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Definitions.hex_03.hex_c2.Def_TwoChoicesSuffice_KOut_Coloring
import Definitions.hex_f1.hex_2e.Def_TwoChoicesSuffice_KOut_Marked
import Theorems.hex_a7.hex_a5.Thm_TwoChoicesSuffice_KOut_lemma_14

open scoped Classical

namespace Lemma16Helpers

open TwoChoicesSuffice.KOut

section UnorderedHelpers

variable {V : Type*} [Fintype V]

lemma mem_choiceSet_of_adj_16 (G : SimpleGraph V) {v u : V} (h : G.Adj v u) :
    u ∈ choiceSet G v := by
  have hne : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩⟩
  simp [choiceSet, hne, h]

lemma adj_of_mem_choiceSet_of_adj_16 (G : SimpleGraph V) {v w u : V}
    (hu : u ∈ choiceSet G v) (hw : G.Adj v w) : G.Adj v u := by
  have hne : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
  unfold choiceSet at hu
  rw [if_pos hne] at hu
  exact (Finset.mem_filter.1 hu).2

lemma mem_outcomes_iff_16 (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k → V) :
    σ ∈ outcomes G k ↔ ∀ v i, σ v i ∈ choiceSet G v := by
  simp [outcomes]

lemma mem_crossingEdges_iff_16 (G H : SimpleGraph V) (e : Sym2 V) :
    e ∈ crossingEdges G H ↔
      e ∈ G.edgeFinset ∧ ∀ u v : V, e = s(u, v) → ¬ H.Reachable u v := by
  simp [crossingEdges]

lemma mem_bridges_iff_16 (H : SimpleGraph V) (e : Sym2 V) :
    e ∈ bridges H ↔ e ∈ H.edgeFinset ∧ H.IsBridge e := by
  simp [bridges]

lemma mem_properColorings_iff_16 (q : ℕ) (H : SimpleGraph V) (c : V → Fin q) :
    c ∈ properColorings q H ↔ ∀ u v, H.Adj u v → c u ≠ c v := by
  simp [properColorings]

lemma mem_reserved_iff_16 (σ : V → Fin 2 → V) (S : Finset V) (v : V) :
    v ∈ reserved σ S ↔ v ∈ S ∧ σ v 1 ∉ S := by
  simp [reserved]


lemma numColorings_restrict_eq (G : SimpleGraph V) (σ : V → Fin 2 → V) (hσ : σ ∈ outcomes G 2) :
    let V' : Set V := {x : V | ∃ y, G.Adj x y}
    let G' : SimpleGraph V' := G.induce V'
    let σ' : V' → Fin 2 → V' := fun x i =>
      ⟨σ x.1 i, by
        obtain ⟨y, hy⟩ := x.2
        have hadj := adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ).1 hσ x.1 i) hy
        exact ⟨x.1, hadj.symm⟩⟩
    (numColorings 10 (prefixGraph G σ 1) : ℝ) =
      (10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} *
        (numColorings 10 (prefixGraph G' σ' 1) : ℝ) := by
  intro V' G' σ'
  let Iso := {x : V // ¬ ∃ y, G.Adj x y}
  have hcard : (properColorings 10 (prefixGraph G σ 1)).card =
      ((properColorings 10 (prefixGraph G' σ' 1)) ×ˢ (Finset.univ : Finset (Iso → Fin 10))).card := by
    refine Finset.card_bij (fun c _ => (fun x => c x.1, fun x => c x.1)) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_product, mem_properColorings_iff_16]
      refine ⟨?_, Finset.mem_univ _⟩
      intro a b hab
      apply (mem_properColorings_iff_16 10 (prefixGraph G σ 1) c).1 hc a.1 b.1
      rcases hab with ⟨hadjG, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
      · exact ⟨hadjG, Or.inl ⟨i, hi, congr_arg Subtype.val heq⟩⟩
      · exact ⟨hadjG, Or.inr ⟨i, hi, congr_arg Subtype.val heq⟩⟩
    · intro c₁ _ c₂ _ heq
      funext x
      by_cases hx : ∃ y, G.Adj x y
      · have h := congr_fun (Prod.mk.inj heq).1 ⟨x, hx⟩; exact h
      · have h := congr_fun (Prod.mk.inj heq).2 ⟨x, hx⟩; exact h
    · rintro ⟨c', d⟩ hmem
      rw [Finset.mem_product] at hmem
      let c : V → Fin 10 := fun x => if hx : ∃ y, G.Adj x y then c' ⟨x, hx⟩ else d ⟨x, hx⟩
      refine ⟨c, ?_, ?_⟩
      · rw [mem_properColorings_iff_16]
        intro a b hab
        have hadjG : G.Adj a b := hab.1
        have ha : ∃ y, G.Adj a y := ⟨b, hadjG⟩
        have hb : ∃ y, G.Adj b y := ⟨a, hadjG.symm⟩
        simp only [c, dif_pos ha, dif_pos hb]
        apply (mem_properColorings_iff_16 10 (prefixGraph G' σ' 1) c').1 hmem.1 ⟨a, ha⟩ ⟨b, hb⟩
        rcases hab with ⟨_, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · exact ⟨hadjG, Or.inl ⟨i, hi, Subtype.ext heq⟩⟩
        · exact ⟨hadjG, Or.inr ⟨i, hi, Subtype.ext heq⟩⟩
      · exact Prod.ext (funext fun x => by dsimp only [c]; rw [dif_pos (show ∃ y, G.Adj x.1 y from x.2)])
          (funext fun x => by dsimp only [c]; rw [dif_neg x.2])
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  unfold numColorings
  rw [hcard]
  push_cast
  ring

lemma mem_directedCycles_iff_16 {W : Type*} [Fintype W] (f : W → W) (Q : Finset W) :
    Q ∈ directedCycles f ↔ ∃ a ∈ Function.periodicPts f, cycleOf f a = Q := by
  simp [directedCycles]

lemma mem_cycleOf_iff_16 {W : Type*} [Fintype W] (f : W → W) (a z : W) :
    z ∈ cycleOf f a ↔ ∃ m ∈ Finset.range (Function.minimalPeriod f a), f^[m] a = z := by
  simp [cycleOf]

lemma prod_sdiff_directedCycles_16 {W : Type*} [Fintype W] (f f' : W → W)
    (hsub : directedCycles f' ⊆ directedCycles f) (g : Finset W → ℝ) :
    ∏ Q ∈ directedCycles f, g Q =
      (∏ Q ∈ directedCycles f', g Q) * (∏ Q ∈ directedCycles f \ directedCycles f', g Q) := by
  rw [← Finset.prod_sdiff hsub, mul_comm]

lemma cycles_ratio_le (G : SimpleGraph V) (σ σ' : V → Fin 2 → V)
    (hσ : σ ∈ outcomes G 2) (hσ' : σ' ∈ outcomes G 2) (v : V) (hv_mem : ∃ y, G.Adj v y)
    (hupd : ∀ x, x ≠ v → σ' x 0 = σ x 0)
    (u : V) (hsep_H1 : ¬ (prefixGraph G σ 1).Reachable v u)
    (hσ'_v0 : σ' v 0 = u) :
    (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹ ≤
      (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ)⁻¹ := by
  let V' : Set V := {x : V | ∃ y, G.Adj x y}
  let G' : SimpleGraph V' := G.induce V'
  have hG' : ∀ x : V', ∃ y : V', G'.Adj x y := fun ⟨x, y, hy⟩ => ⟨⟨y, x, hy.symm⟩, hy⟩
  let σr : V' → Fin 2 → V' := fun x i =>
    ⟨σ x.1 i, by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨x.1, (adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ).1 hσ x.1 i) hy).symm⟩⟩
  let σr' : V' → Fin 2 → V' := fun x i =>
    ⟨σ' x.1 i, by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨x.1, (adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ').1 hσ' x.1 i) hy).symm⟩⟩
  have hσr : σr ∈ outcomes G' 2 := by
    rw [mem_outcomes_iff_16]
    intro x i
    apply mem_choiceSet_of_adj_16 G'
    obtain ⟨y, hy⟩ := x.2
    exact adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ).1 hσ x.1 i) hy
  have hσr' : σr' ∈ outcomes G' 2 := by
    rw [mem_outcomes_iff_16]
    intro x i
    apply mem_choiceSet_of_adj_16 G'
    obtain ⟨y, hy⟩ := x.2
    exact adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ').1 hσ' x.1 i) hy
  have hL1 := lemma_14 G' hG' σr hσr 10 (by omega)
  have hL1' := lemma_14 G' hG' σr' hσr' 10 (by omega)
  have hR1 := numColorings_restrict_eq G σ hσ
  have hR1' := numColorings_restrict_eq G σ' hσ'
  let f : V' → V' := fun x => σr x 0
  let f' : V' → V' := fun x => σr' x 0
  let vr : V' := ⟨v, hv_mem⟩
  have hvr_not_per : vr ∉ Function.periodicPts f' := by
    intro hper
    obtain ⟨p, hp_pos, hp_eq⟩ := hper
    have hiter : ∀ m : ℕ, (f'^[m] (f' vr)).1 = v →
        (prefixGraph G σ 1).Reachable u v := by
      intro m hm
      have hgen : ∀ k (x : V'), (∀ j < k, (f'^[j] x).1 ≠ v) →
          (prefixGraph G σ 1).Reachable x.1 (f'^[k] x).1 := by
        intro k
        induction k with
        | zero => intro x _; exact SimpleGraph.Reachable.refl _
        | @succ k ih =>
          intro x hne
          have hx_ne : x.1 ≠ v := hne 0 (Nat.zero_lt_succ k)
          have hstep : f' x = σr x 0 := Subtype.ext (hupd x.1 hx_ne)
          have hadj1 : (prefixGraph G σ 1).Adj x.1 (f' x).1 := by
            rw [hstep]
            obtain ⟨y, hy⟩ := x.2
            have hadjG := adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ).1 hσ x.1 0) hy
            exact ⟨hadjG, Or.inl ⟨0, by simp, rfl⟩⟩
          have hrest := ih (f' x) (fun j hj => by
            rw [← Function.iterate_succ_apply]
            exact hne (j + 1) (Nat.succ_lt_succ hj))
          rw [Function.iterate_succ_apply]
          exact (SimpleGraph.Adj.reachable hadj1).trans hrest
      have hex : ∃ m₀ ≤ m, (f'^[m₀] (f' vr)).1 = v := ⟨m, le_rfl, hm⟩
      let m₀ := Nat.find hex
      have hm₀_spec := Nat.find_spec hex
      have hne_lt : ∀ j < m₀, (f'^[j] (f' vr)).1 ≠ v := fun j hj heqj =>
        Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hm₀_spec.1, heqj⟩
      have hr := hgen m₀ (f' vr) hne_lt
      have hf'vr : (f' vr).1 = u := hσ'_v0
      rw [hf'vr, hm₀_spec.2] at hr
      exact hr
    have hfp : f'^[p - 1] (f' vr) = vr := by
      rw [← Function.iterate_succ_apply f' (p - 1) vr, show (p - 1).succ = p by omega]
      exact hp_eq
    exact hsep_H1 (SimpleGraph.Reachable.symm (hiter (p - 1) (congr_arg Subtype.val hfp)))
  have hsub_cyc : directedCycles f' ⊆ directedCycles f := by
    intro Q hQ
    rw [mem_directedCycles_iff_16] at hQ ⊢
    obtain ⟨a, ha_per, rfl⟩ := hQ
    have hvr_notin : vr ∉ cycleOf f' a := by
      intro hmem
      rw [mem_cycleOf_iff_16] at hmem
      obtain ⟨m, _, hm⟩ := hmem
      apply hvr_not_per
      rw [← hm]
      obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
      refine ⟨p, hp_pos, ?_⟩
      change f'^[p] (f'^[m] a) = f'^[m] a
      rw [← Function.iterate_add_apply f' p m a, Nat.add_comm p m, Function.iterate_add_apply f' m p a, hp_eq]
    have hagree : ∀ m : ℕ, f'^[m] a = f^[m] a := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hm_in : f'^[m] a ∈ cycleOf f' a := by
          rw [mem_cycleOf_iff_16]
          exact ⟨m % Function.minimalPeriod f' a, Finset.mem_range.2 (Nat.mod_lt _
            (Function.minimalPeriod_pos_of_mem_periodicPts ha_per)),
            Function.iterate_mod_minimalPeriod_eq (f := f') (x := a)⟩
        have hne : (f'^[m] a) ≠ vr := fun h => hvr_notin (h ▸ hm_in)
        have hne_val : (f^[m] a).1 ≠ v := by rw [← ih]; exact fun h => hne (Subtype.ext h)
        exact Subtype.ext (hupd _ hne_val)
    have ha_per_f : a ∈ Function.periodicPts f := by
      obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
      exact ⟨p, hp_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt, hagree p] using hp_eq⟩
    refine ⟨a, ha_per_f, ?_⟩
    have hper_eq : Function.minimalPeriod f a = Function.minimalPeriod f' a := by
      unfold Function.minimalPeriod
      rw [dif_pos ha_per_f, dif_pos ha_per]
      congr 1; funext p
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hagree]
    unfold cycleOf
    rw [hper_eq]
    congr 1; funext m; exact (hagree m).symm
  let factor (Q : Finset V') : ℝ := 1 + (-1 : ℝ) ^ Q.card / ((10 : ℝ) - 1) ^ (Q.card - 1)
  have hfac_ge : ∀ Q ∈ directedCycles f, (80 / 81 : ℝ) ≤ factor Q := by
    intro Q hQ
    rw [mem_directedCycles_iff_16] at hQ
    obtain ⟨a, ha_per, rfl⟩ := hQ
    have h2 : 2 ≤ (cycleOf f a).card := by
      have ha_in : a ∈ cycleOf f a := by
        rw [mem_cycleOf_iff_16]
        exact ⟨0, Finset.mem_range.2 (Function.minimalPeriod_pos_of_mem_periodicPts ha_per), rfl⟩
      have hne : f a ≠ a := by
        intro h
        have hfa := congr_arg Subtype.val h
        obtain ⟨y, hy⟩ := a.2
        have hadj := adj_of_mem_choiceSet_of_adj_16 G ((mem_outcomes_iff_16 G 2 σ).1 hσ a.1 0) hy
        exact G.ne_of_adj hadj hfa.symm
      have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ha_per
      have hmp_gt : 1 < Function.minimalPeriod f a := by
        by_contra hle
        have h1 : Function.minimalPeriod f a = 1 := by omega
        have hf1 : f^[1] a = a := h1 ▸ Function.iterate_minimalPeriod (f := f) (x := a)
        exact hne (by simpa using hf1)
      have hfa_in : f a ∈ cycleOf f a := by
        rw [mem_cycleOf_iff_16]
        exact ⟨1, Finset.mem_range.2 hmp_gt, rfl⟩
      exact Finset.one_lt_card.2 ⟨a, ha_in, f a, hfa_in, hne.symm⟩
    dsimp only [factor]
    norm_num
    rcases Nat.even_or_odd (cycleOf f a).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (-1 : ℝ) ^ (cycleOf f a).card = 1 := by rw [hk, ← two_mul]; simp [pow_mul]
      rw [this]
      have hpos : (0 : ℝ) ≤ 1 / (9 : ℝ) ^ ((cycleOf f a).card - 1) := by positivity
      linarith
    · have : (-1 : ℝ) ^ (cycleOf f a).card = -1 := by rw [hk, pow_add, pow_mul]; norm_num
      rw [this]
      have h3 : 3 ≤ (cycleOf f a).card := by omega
      have hpow : (9 : ℝ) ^ 2 ≤ (9 : ℝ) ^ ((cycleOf f a).card - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : (1 : ℝ) / (9 : ℝ) ^ ((cycleOf f a).card - 1) ≤ 1 / 81 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        exact_mod_cast hpow
      rw [neg_div]
      linarith
  have hdiff_le_one : (directedCycles f \ directedCycles f').card ≤ 1 := by
    rw [Finset.card_le_one]
    intro Q₁ hQ₁ Q₂ hQ₂
    have hv_in : ∀ Q ∈ directedCycles f \ directedCycles f', vr ∈ Q := by
      intro Q hQ
      rw [Finset.mem_sdiff] at hQ
      by_contra hnot
      apply hQ.2
      rw [mem_directedCycles_iff_16] at hQ ⊢
      obtain ⟨a, ha_per, rfl⟩ := hQ.1
      have hagree : ∀ m : ℕ, f'^[m] a = f^[m] a := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          have hm_in : f^[m] a ∈ cycleOf f a := by
            rw [mem_cycleOf_iff_16]
            exact ⟨m % Function.minimalPeriod f a, Finset.mem_range.2 (Nat.mod_lt _
              (Function.minimalPeriod_pos_of_mem_periodicPts ha_per)),
              Function.iterate_mod_minimalPeriod_eq (f := f) (x := a)⟩
          have hne_val : (f^[m] a).1 ≠ v := fun h => hnot (by
            have hsub : f^[m] a = vr := Subtype.ext h
            rw [← hsub]; exact hm_in)
          exact Subtype.ext (hupd _ hne_val)
      have ha_per' : a ∈ Function.periodicPts f' := by
        obtain ⟨p, hp_pos, hp_eq⟩ := ha_per
        exact ⟨p, hp_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt, hagree p] using hp_eq⟩
      refine ⟨a, ha_per', ?_⟩
      have hper_eq : Function.minimalPeriod f' a = Function.minimalPeriod f a := by
        unfold Function.minimalPeriod
        rw [dif_pos ha_per', dif_pos ha_per]
        congr 1; funext p
        simp only [Function.IsPeriodicPt, Function.IsFixedPt, hagree]
      unfold cycleOf; rw [hper_eq]; congr 1; funext m; exact hagree m
    have hv1 := hv_in Q₁ hQ₁
    have hv2 := hv_in Q₂ hQ₂
    have hcyc_eq : ∀ a₁ ∈ Function.periodicPts f, ∀ a₂ ∈ Function.periodicPts f,
        vr ∈ cycleOf f a₁ → vr ∈ cycleOf f a₂ → cycleOf f a₁ = cycleOf f a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv1 hv2
      rw [mem_cycleOf_iff_16] at hv1 hv2
      obtain ⟨m₁, _, hm₁⟩ := hv1
      obtain ⟨m₂, _, hm₂⟩ := hv2
      have hsub_c : ∀ {b₁ b₂ : V'} {k₁ k₂ : ℕ},
          b₁ ∈ Function.periodicPts f → b₂ ∈ Function.periodicPts f →
          f^[k₁] b₁ = vr → f^[k₂] b₂ = vr → cycleOf f b₁ ⊆ cycleOf f b₂ := by
        intro b₁ b₂ k₁ k₂ hb₁ hb₂ hkb1 hkb2 z hz
        rw [mem_cycleOf_iff_16] at hz ⊢
        obtain ⟨k, _, hk⟩ := hz
        have hp1 := Function.minimalPeriod_pos_of_mem_periodicPts hb₁
        have hp2 := Function.minimalPeriod_pos_of_mem_periodicPts hb₂
        have hper1 : Function.IsPeriodicPt f (Function.minimalPeriod f b₁) b₁ :=
          Function.isPeriodicPt_minimalPeriod f b₁
        have hper2 : Function.IsPeriodicPt f (Function.minimalPeriod f b₂) b₂ :=
          Function.isPeriodicPt_minimalPeriod f b₂
        let p₁ := Function.minimalPeriod f b₁
        let p₂ := Function.minimalPeriod f b₂
        let d := k + k₁ * p₁ - k₁
        have hp_mul : ∀ n : ℕ, f^[n * p₁] b₁ = b₁ := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.succ_mul, Function.iterate_add_apply, hper1.eq, ih]
        have hd_eq : f^[k + k₁ * p₁] b₁ = f^[k] b₁ := by
          rw [Function.iterate_add_apply, hp_mul k₁]
        have hdm : d + k₁ = k + k₁ * p₁ := Nat.sub_add_cancel (by
          calc k₁ = k₁ * 1 := (mul_one k₁).symm
            _ ≤ k₁ * p₁ := Nat.mul_le_mul_left k₁ hp1
            _ ≤ k + k₁ * p₁ := Nat.le_add_left _ _)
        have hz_vr : f^[d] vr = z := by
          rw [← hkb1, ← Function.iterate_add_apply, hdm, hd_eq, hk]
        have hz_b2 : f^[d + k₂] b₂ = z := by
          rw [Function.iterate_add_apply, hkb2, hz_vr]
        refine ⟨(d + k₂) % p₂, Finset.mem_range.2 (Nat.mod_lt (d + k₂) hp2), ?_⟩
        rw [Function.iterate_mod_minimalPeriod_eq, hz_b2]
      exact Finset.Subset.antisymm (hsub_c ha₁ ha₂ hm₁ hm₂) (hsub_c ha₂ ha₁ hm₂ hm₁)
    rw [Finset.mem_sdiff] at hQ₁ hQ₂
    obtain ⟨a₁, ha₁, rfl⟩ := (mem_directedCycles_iff_16 f Q₁).1 hQ₁.1
    obtain ⟨a₂, ha₂, rfl⟩ := (mem_directedCycles_iff_16 f Q₂).1 hQ₂.1
    exact hcyc_eq a₁ ha₁ a₂ ha₂ hv1 hv2
  have hprod_le : (80 / 81 : ℝ) * (∏ Q ∈ directedCycles f', factor Q) ≤
      ∏ Q ∈ directedCycles f, factor Q := by
    rw [prod_sdiff_directedCycles_16 f f' hsub_cyc factor]
    have hdiff_ge : (80 / 81 : ℝ) ≤ ∏ Q ∈ directedCycles f \ directedCycles f', factor Q := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdiff_le_one with h0 | h1
      · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty]; norm_num
      · obtain ⟨Q₀, hQ₀⟩ := Finset.card_eq_one.1 h1
        rw [hQ₀, Finset.prod_singleton]
        exact hfac_ge Q₀ (Finset.mem_sdiff.1 (hQ₀ ▸ Finset.mem_singleton_self Q₀)).1
    have hprod'_nn : 0 ≤ ∏ Q ∈ directedCycles f', factor Q := by
      apply Finset.prod_nonneg
      intro Q hQ
      exact le_trans (by norm_num) (hfac_ge Q (hsub_cyc hQ))
    rw [mul_comm (∏ Q ∈ directedCycles f', factor Q)]
    refine mul_le_mul_of_nonneg_right ?_ hprod'_nn
    convert hdiff_ge; rfl
  have hnum'_pos : (0 : ℝ) < (numColorings 10 (prefixGraph G σ' 1) : ℝ) := by
    unfold numColorings
    exact Nat.cast_pos.2 (Finset.Nonempty.card_pos (properColorings_prefixOne_nonempty G σ'))
  have hratio : (80 / 81 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ) ≤
      (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
    rw [hR1, hR1', hL1, hL1']
    have hK_nn : 0 ≤ (10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} * ((10 : ℝ) - 1) ^ Fintype.card V' := by
      positivity
    calc (80 / 81 : ℝ) * ((10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} *
            (((10 : ℝ) - 1) ^ Fintype.card V' * ∏ Q ∈ directedCycles f', factor Q))
        = ((10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} * ((10 : ℝ) - 1) ^ Fintype.card V') *
            ((80 / 81 : ℝ) * ∏ Q ∈ directedCycles f', factor Q) := by ring
      _ ≤ ((10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} * ((10 : ℝ) - 1) ^ Fintype.card V') *
            ∏ Q ∈ directedCycles f, factor Q := mul_le_mul_of_nonneg_left hprod_le hK_nn
      _ = (10 : ℝ) ^ Fintype.card {x : V // ¬ ∃ y, G.Adj x y} *
            (((10 : ℝ) - 1) ^ Fintype.card V' * ∏ Q ∈ directedCycles f, factor Q) := by ring
  calc (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹
      ≤ ((80 / 81 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hratio
    _ = (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ)⁻¹ := by ring

lemma card_properColorings_zeroSet (H : SimpleGraph V) (S : Finset V) :
    ((properColorings 10 H).filter (fun c => zeroSet c = S)).card =
      if ∀ a ∈ S, ∀ b ∈ S, ¬ H.Adj a b then
        numColorings 9 (H.induce {x : V | x ∉ S})
      else 0 := by
  split_ifs with hS
  · unfold numColorings
    apply Finset.card_bij (fun c hc (x : {x : V | x ∉ S}) =>
      Fin.pred (c x.1) (by
        intro h0
        have hzero : zeroSet c = S := (Finset.mem_filter.1 hc).2
        have : x.1 ∈ zeroSet c := by simp [zeroSet, h0]
        rw [hzero] at this
        exact x.2 this))
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [mem_properColorings_iff_16] at hc ⊢
      intro a b hab
      rw [SimpleGraph.induce_adj] at hab
      intro heq
      have hpred := congr_arg Fin.succ heq
      rw [Fin.succ_pred, Fin.succ_pred] at hpred
      exact hc.1 a.1 b.1 hab hpred
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_filter] at hc₁ hc₂
      funext x
      by_cases hx : x ∈ S
      · have h1 : c₁ x = 0 := by
          have := hc₁.2 ▸ hx; simpa [zeroSet] using this
        have h2 : c₂ x = 0 := by
          have := hc₂.2 ▸ hx; simpa [zeroSet] using this
        rw [h1, h2]
      · have := congr_arg Fin.succ (congr_fun heq ⟨x, hx⟩)
        simpa [Fin.succ_pred] using this
    · intro cU hcU
      rw [mem_properColorings_iff_16] at hcU
      refine ⟨fun x => if hx : x ∈ S then 0 else Fin.succ (cU ⟨x, hx⟩), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_properColorings_iff_16]
          intro a b hab
          by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
          · exact absurd hab (hS a ha b hb)
          · simp [ha, hb, (Fin.succ_ne_zero _).symm]
          · simp [ha, hb, Fin.succ_ne_zero]
          · simp only [ha, hb, ↓reduceDIte, ne_eq, Fin.succ_inj]
            exact hcU ⟨a, ha⟩ ⟨b, hb⟩ (SimpleGraph.induce_adj.2 hab)
        · ext x
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x ∈ S
          · simp [hx]
          · simp [hx, Fin.succ_ne_zero]
      · funext x
        dsimp only
        split_ifs with h
        · exact absurd h x.2
        · exact Fin.pred_succ _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hzero
    push Not at hS
    obtain ⟨a, ha, b, hb, hab⟩ := hS
    rw [mem_properColorings_iff_16] at hc
    have hca : c a = 0 := by
      have ha' : a ∈ zeroSet c := hzero.symm ▸ ha
      simpa [zeroSet] using ha'
    have hcb : c b = 0 := by
      have hb' : b ∈ zeroSet c := hzero.symm ▸ hb
      simpa [zeroSet] using hb'
    exact hc a b hab (hca.trans hcb.symm)

lemma sum_le_sum_of_injOn_16 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (g : β → ℝ)
    (hf : ∀ x ∈ s, f x ∈ t)
    (hinj : ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂)
    (hnn : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, g (f x) ≤ ∑ y ∈ t, g y := by
  rw [← Finset.sum_image (f := g) (fun x₁ hx₁ x₂ hx₂ => hinj x₁ hx₁ x₂ hx₂)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hf x hx
  · intro y hy _; exact hnn y hy

lemma numColorings_induce_shift (G : SimpleGraph V) (σ σ' : V → Fin 2 → V)
    (S : Finset V) (v u : V)
    (hv_notS : v ∉ S)
    (hupd : ∀ x, x ≠ v → σ' x 0 = σ x 0)
    (hσ'_v0 : σ' v 0 = u)
    (hsep : ¬ (prefixGraph G σ 1).Reachable v u) :
    (numColorings 9 ((prefixGraph G σ 1).induce {x : V | x ∉ S}) : ℝ) ≤
      (9 / 8 : ℝ) * (numColorings 9 ((prefixGraph G σ' 1).induce {x : V | x ∉ S}) : ℝ) := by
  let U := {x : V | x ∉ S}
  let H := prefixGraph G σ 1
  let H' := prefixGraph G σ' 1
  let HU := H.induce U
  let HU' := H'.induce U
  let Hminus : SimpleGraph U :=
    { Adj := fun x y => G.Adj x.1 y.1 ∧
        ((x.1 ≠ v ∧ σ x.1 0 = y.1) ∨ (y.1 ≠ v ∧ σ y.1 0 = x.1))
      symm := ⟨by rintro x y ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨by rintro x ⟨h1, _⟩; exact G.loopless.irrefl x.1 h1⟩ }
  have hminus_le_HU : Hminus ≤ HU := by
    intro x y ⟨hadj, hxy⟩
    rw [SimpleGraph.induce_adj]
    refine ⟨hadj, ?_⟩
    rcases hxy with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl ⟨0, by simp, h⟩
    · exact Or.inr ⟨0, by simp, h⟩
  have hZ_le : numColorings 9 HU ≤ numColorings 9 Hminus := by
    unfold numColorings
    apply Finset.card_le_card
    intro c hc
    rw [mem_properColorings_iff_16] at hc ⊢
    intro x y hxy
    exact hc x y (hminus_le_HU hxy)
  have hZ'_ge : (8 : ℝ) * (numColorings 9 Hminus : ℝ) ≤ (9 : ℝ) * (numColorings 9 HU' : ℝ) := by
    by_cases hcond : u ∈ U ∧ G.Adj v u
    · obtain ⟨huU, hadjG⟩ := hcond
      let vU : U := ⟨v, hv_notS⟩
      let uU : U := ⟨u, huU⟩
      have hsep_minus : ¬ Hminus.Reachable vU uU := by
        intro hr
        apply hsep
        have h1 : Hminus.Reachable vU uU → HU.Reachable vU uU := fun h => h.mono hminus_le_HU
        obtain ⟨q⟩ := h1 hr
        have hwalk : ∀ {a b : U} (q : HU.Walk a b), H.Reachable a.1 b.1 := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ih =>
            exact (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.1 hxy)).trans ih
        exact hwalk q
      have hHU'_sub : ∀ c : U → Fin 9,
          c ∈ properColorings 9 HU' ↔ c ∈ properColorings 9 Hminus ∧ c vU ≠ c uU := by
        intro c
        simp only [mem_properColorings_iff_16]
        constructor
        · intro hc
          refine ⟨fun x y hxy => hc x y ?_, hc vU uU ?_⟩
          · rw [SimpleGraph.induce_adj]
            rcases hxy with ⟨hadj, ⟨hxv, heq⟩ | ⟨hyv, heq⟩⟩
            · exact ⟨hadj, Or.inl ⟨0, by simp, by rw [hupd x.1 hxv, heq]⟩⟩
            · exact ⟨hadj, Or.inr ⟨0, by simp, by rw [hupd y.1 hyv, heq]⟩⟩
          · rw [SimpleGraph.induce_adj]
            exact ⟨hadjG, Or.inl ⟨0, by simp, hσ'_v0⟩⟩
        · rintro ⟨hc, hne⟩ x y hxy
          rw [SimpleGraph.induce_adj] at hxy
          rcases hxy with ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
          · have hi0 : i = 0 := by ext; omega
            subst hi0
            by_cases hxv : x.1 = v
            · have hxv' : x = vU := Subtype.ext hxv
              have hyu' : y = uU := Subtype.ext (by rw [← heq, hxv, hσ'_v0])
              rw [hxv', hyu']; exact hne
            · exact hc x y ⟨hadj, Or.inl ⟨hxv, by rw [← hupd x.1 hxv, heq]⟩⟩
          · have hi0 : i = 0 := by ext; omega
            subst hi0
            by_cases hyv : y.1 = v
            · have hyv' : y = vU := Subtype.ext hyv
              have hxu' : x = uU := Subtype.ext (by rw [← heq, hyv, hσ'_v0])
              rw [hxu', hyv']; exact hne.symm
            · exact hc x y ⟨hadj, Or.inr ⟨hyv, by rw [← hupd y.1 hyv, heq]⟩⟩
      let P := properColorings 9 Hminus
      let shift (c : U → Fin 9) (k : Fin 9) : U → Fin 9 :=
        fun x => if Hminus.Reachable vU x then c x + k else c x
      have hshift_mem : ∀ c ∈ P, ∀ k : Fin 9, shift c k ∈ P := by
        intro c hc k
        rw [mem_properColorings_iff_16] at hc ⊢
        intro x y hxy
        have hreach : Hminus.Reachable vU x ↔ Hminus.Reachable vU y :=
          ⟨fun h => h.trans (SimpleGraph.Adj.reachable hxy),
           fun h => h.trans (SimpleGraph.Adj.reachable hxy.symm)⟩
        dsimp only [shift]
        by_cases hx : Hminus.Reachable vU x
        · have hy : Hminus.Reachable vU y := hreach.1 hx
          simp only [hx, hy, ↓reduceIte, ne_eq, add_left_inj]
          exact hc x y hxy
        · have hy : ¬ Hminus.Reachable vU y := fun h => hx (hreach.2 h)
          simp only [hx, hy, ↓reduceIte]
          exact hc x y hxy
      have hshift_inv : ∀ c k, shift (shift c k) (-k) = c := by
        intro c k; funext x; dsimp only [shift]
        split_ifs <;> simp
      have hshift_bij : ∀ k : Fin 9,
          (P.filter (fun c => shift c k vU ≠ shift c k uU)).card =
          (P.filter (fun c => c vU ≠ c uU)).card := by
        intro k
        apply Finset.card_bij (fun c _ => shift c k)
        · intro c hc
          rw [Finset.mem_filter] at hc ⊢
          exact ⟨hshift_mem c hc.1 k, hc.2⟩
        · intro c₁ _ c₂ _ heq
          have := congr_arg (fun f => shift f (-k)) heq
          simpa [hshift_inv] using this
        · intro c' hc'
          rw [Finset.mem_filter] at hc'
          have hinv2 : shift (shift c' (-k)) k = c' := by simpa using hshift_inv c' (-k)
          refine ⟨shift c' (-k), Finset.mem_filter.2 ⟨hshift_mem c' hc'.1 (-k), ?_⟩, hinv2⟩
          rw [hinv2]; exact hc'.2
      have hcard_eq : (numColorings 9 HU') = (P.filter (fun c => c vU ≠ c uU)).card := by
        unfold numColorings
        congr 1; ext c
        simp only [Finset.mem_filter]
        exact hHU'_sub c
      have hsum_nat : 9 * (P.filter (fun c => c vU ≠ c uU)).card = 8 * P.card := by
        calc 9 * (P.filter (fun c => c vU ≠ c uU)).card
            = ∑ _k : Fin 9, (P.filter (fun c => c vU ≠ c uU)).card := by
              simp [Finset.sum_const, smul_eq_mul]
          _ = ∑ k : Fin 9, (P.filter (fun c => shift c k vU ≠ shift c k uU)).card := by
              apply Finset.sum_congr rfl; intro k _; exact (hshift_bij k).symm
          _ = ∑ k : Fin 9, ∑ c ∈ P, if shift c k vU ≠ shift c k uU then 1 else 0 := by
              apply Finset.sum_congr rfl; intro k _; simp [Finset.card_filter]
          _ = ∑ c ∈ P, ∑ k : Fin 9, if shift c k vU ≠ shift c k uU then 1 else 0 := Finset.sum_comm
          _ = ∑ c ∈ P, 8 := by
              apply Finset.sum_congr rfl; intro c _
              have hfilt : (Finset.univ.filter fun k : Fin 9 => shift c k vU ≠ shift c k uU) =
                  Finset.univ.erase (c uU - c vU) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                  shift, SimpleGraph.Reachable.refl vU, hsep_minus, ↓reduceIte]
                constructor
                · intro hne; refine ⟨fun heq => hne ?_, trivial⟩
                  rw [heq, add_sub_cancel]
                · rintro ⟨hne, _⟩ heq; apply hne
                  rw [← heq]; simp [eq_sub_iff_add_eq']
              rw [← Finset.card_filter, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _)]
              simp
          _ = 8 * P.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard_eq]
      exact_mod_cast hsum_nat.ge
    · have hHU'_eq : HU' = Hminus := by
        ext x y
        rw [SimpleGraph.induce_adj]
        constructor
        · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
          · have hi0 : i = 0 := by ext; omega
            subst hi0
            by_cases hxv : x.1 = v
            · exfalso; apply hcond
              have hyu : y.1 = u := by rw [← heq, hxv, hσ'_v0]
              refine ⟨hyu ▸ y.2, ?_⟩
              rw [← hxv, ← hyu]; exact hadj
            · exact ⟨hadj, Or.inl ⟨hxv, by rw [← hupd x.1 hxv, heq]⟩⟩
          · have hi0 : i = 0 := by ext; omega
            subst hi0
            by_cases hyv : y.1 = v
            · exfalso; apply hcond
              have hxu : x.1 = u := by rw [← heq, hyv, hσ'_v0]
              refine ⟨hxu ▸ x.2, ?_⟩
              rw [← hyv, ← hxu]; exact hadj.symm
            · exact ⟨hadj, Or.inr ⟨hyv, by rw [← hupd y.1 hyv, heq]⟩⟩
        · rintro ⟨hadj, ⟨hxv, heq⟩ | ⟨hyv, heq⟩⟩
          · exact ⟨hadj, Or.inl ⟨0, by simp, by rw [hupd x.1 hxv, heq]⟩⟩
          · exact ⟨hadj, Or.inr ⟨0, by simp, by rw [hupd y.1 hyv, heq]⟩⟩
      rw [hHU'_eq]
      have : (0 : ℝ) ≤ (numColorings 9 Hminus : ℝ) := Nat.cast_nonneg _
      linarith
  have hZ_real : (numColorings 9 HU : ℝ) ≤ (numColorings 9 Hminus : ℝ) := Nat.cast_le.2 hZ_le
  linarith

end UnorderedHelpers

section OrderedHelpers

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma reachable_leader_16 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  let s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this.symm
  unfold leader
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

lemma leader_congr_16 (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      Finset.univ.filter fun x => H.Reachable v x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  congr 1
  simp_rw [hset]

lemma rankKey_le_leader_16 (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable v u) :
    rankKey w u ≤ rankKey w (leader w H v) := by
  let s := Finset.univ.filter fun x => H.Reachable v x
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hu : u ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
  have hle := Finset.le_sup' (rankKey w) hu
  have htop : rankKey w (ofLex (s.sup' hs (rankKey w))).2 = s.sup' hs (rankKey w) := by
    obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
      have := congr_arg (fun x => (ofLex x).2) haeq
      simpa [rankKey] using this.symm
    rw [← hrank]
    exact haeq.symm
  rw [leader, htop]
  exact hle

lemma leader_idem_16 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    leader w H (leader w H v) = leader w H v :=
  (leader_congr_16 w H (reachable_leader_16 w H v)).symm

lemma leader_eq_of_le_16 (w : V → ℕ) {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {v : V}
    (hv : leader w H₂ v = v) : leader w H₁ v = v := by
  have hr1 : H₁.Reachable v (leader w H₁ v) := reachable_leader_16 w H₁ v
  have hr2 : H₂.Reachable v (leader w H₁ v) := hr1.mono hle
  have hk := rankKey_le_leader_16 w H₂ hr2
  rw [hv] at hk
  have hge : rankKey w v ≤ rankKey w (leader w H₁ v) :=
    rankKey_le_leader_16 w H₁ (SimpleGraph.Reachable.refl v)
  have heq := le_antisymm hk hge
  have := congr_arg (fun x => (ofLex x).2) heq
  simpa [rankKey] using this


lemma bridge_edge_idxOf_shortest (H : SimpleGraph V) (e : Sym2 V) (v u m : V)
    (he_eq : e = s(v, u))
    (hsep : ¬ (H.deleteEdges {e}).Reachable v m)
    (hu_m : (H.deleteEdges {e}).Reachable u m) :
    ∀ {a b : V} (q : H.Walk a b), b = m → q.length = H.dist a b →
      (H.deleteEdges {e}).Reachable v a →
      e ∈ q.edges ∧ H.dist v b ≤ q.length ∧ q.edges.idxOf e = q.length - H.dist v b := by
  intro a b q hb hlen hreach
  induction q with
  | nil => subst hb; exact absurd hreach hsep
  | @cons u0 v0 w0 hxy q' ih =>
    subst hb
    have hlen' : q'.length = H.dist v0 w0 := by
      have h1 : H.dist u0 w0 ≤ q'.length + 1 := hlen.symm.le
      obtain ⟨p, hp⟩ := q'.reachable.exists_walk_length_eq_dist
      have h2 : H.dist u0 w0 ≤ H.dist v0 w0 + 1 := by
        calc H.dist u0 w0 ≤ (SimpleGraph.Walk.cons hxy p).length := SimpleGraph.dist_le _
          _ = H.dist v0 w0 + 1 := by simp [hp]
      have h3 : H.dist v0 w0 ≤ q'.length := SimpleGraph.dist_le q'
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
    by_cases heab : s(u0, v0) = e
    · have ha_v : u0 = v ∧ v0 = u := by
        rcases Sym2.eq_iff.1 (heab.trans he_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact False.elim (hsep (hreach.trans hu_m))
      rcases ha_v with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [SimpleGraph.Walk.edges_cons, heab]
      · exact hlen ▸ le_rfl
      · simp [SimpleGraph.Walk.edges_cons, heab, hlen]
    · have hxy_del : (H.deleteEdges {e}).Adj u0 v0 := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy, fun h => heab (by simpa using h)⟩
      have hreach' : (H.deleteEdges {e}).Reachable v v0 :=
        hreach.trans (SimpleGraph.Adj.reachable hxy_del)
      obtain ⟨hmem, hle, hidx⟩ := ih rfl hlen' hreach'
      refine ⟨?_, ?_, ?_⟩
      · simp [SimpleGraph.Walk.edges_cons, hmem]
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.length_cons]
        rw [List.idxOf_cons_ne q'.edges heab, hidx]
        omega

lemma dist_eq_of_deleteEdges_sub (H H' : SimpleGraph V) (e : Sym2 V) (v u m : V)
    (hsub : H'.deleteEdges {e} ≤ H)
    (he_in : e ∈ H'.edgeFinset) (he_eq : e = s(v, u))
    (hcomp_adj : ∀ a b, H.Reachable u a → H.Reachable u b → H.Adj a b → (H'.deleteEdges {e}).Adj a b)
    (hsep_H : ¬ H.Reachable v u) (hm_u : H.Reachable u m) :
    H'.dist u m = H.dist u m ∧ H'.dist v m = H.dist u m + 1 := by
  have he_adj : H'.Adj v u := by
    have := he_in; rw [he_eq, SimpleGraph.mem_edgeFinset] at this; exact this
  have hsep_del_vu : ¬ (H'.deleteEdges {e}).Reachable v u :=
    fun hr => hsep_H (hr.mono hsub)
  have hu_del_m : (H'.deleteEdges {e}).Reachable u m := by
    obtain ⟨q⟩ := hm_u
    have hq : ∀ {a b : V} (q : H.Walk a b), H.Reachable u a → (H'.deleteEdges {e}).Reachable a b := by
      intro a b q ha
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q' ih =>
        have hy : H.Reachable u y := ha.trans (SimpleGraph.Adj.reachable hxy)
        exact (SimpleGraph.Adj.reachable (hcomp_adj x y ha hy hxy)).trans (ih hy)
    exact hq q (SimpleGraph.Reachable.refl u)
  have hsep_del_vm : ¬ (H'.deleteEdges {e}).Reachable v m :=
    fun hr => hsep_del_vu (hr.trans hu_del_m.symm)
  have hle1 : H'.dist u m ≤ H.dist u m := by
    obtain ⟨q, hq⟩ := hm_u.exists_walk_length_eq_dist
    have hq_del : ∀ {a b : V} (q : H.Walk a b), H.Reachable u a →
        ∃ q' : (H'.deleteEdges {e}).Walk a b, q'.length = q.length := by
      intro a b q ha
      induction q with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y z hxy q' ih =>
        have hy : H.Reachable u y := ha.trans (SimpleGraph.Adj.reachable hxy)
        obtain ⟨q'', hlen''⟩ := ih hy
        exact ⟨.cons (hcomp_adj x y ha hy hxy) q'', by simp [hlen'']⟩
    obtain ⟨q', hlen'⟩ := hq_del q (SimpleGraph.Reachable.refl u)
    have hq_H' : ∀ {a b : V} (q0 : (H'.deleteEdges {e}).Walk a b),
        ∃ q1 : H'.Walk a b, q1.length = q0.length := by
      have hle_del : H'.deleteEdges {e} ≤ H' := fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1
      intro a b q0
      induction q0 with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y z hxy _ ih =>
        obtain ⟨q1, hlen1⟩ := ih
        exact ⟨.cons (hle_del hxy) q1, by simp [hlen1]⟩
    obtain ⟨q'', hlen''⟩ := hq_H' q'
    calc H'.dist u m ≤ q''.length := SimpleGraph.dist_le q''
      _ = H.dist u m := by rw [hlen'', hlen', hq]
  have hle2 : H.dist u m ≤ H'.dist u m := by
    obtain ⟨q, hq⟩ := (hu_del_m.mono (fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1)).exists_walk_length_eq_dist
    have hstrong : ∀ n : ℕ, ∀ a (q : H'.Walk a m), q.length ≤ n →
        (H'.deleteEdges {e}).Reachable u a → H.dist a m ≤ q.length := by
      intro n
      induction n with
      | zero =>
        intro a q hlen _
        cases q with
        | nil => simp
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro a q hlen ha
        cases q with
        | nil => simp
        | @cons a b m hxy q' =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          by_cases heab : s(a, b) = e
          · have ha_u : a = u ∧ b = v := by
              rcases Sym2.eq_iff.1 (heab.trans he_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact False.elim (hsep_del_vu ha.symm)
              · exact ⟨rfl, rfl⟩
            have hq'_del : ∀ {c d : V} (q0 : H'.Walk c d), d = m → u ∉ q0.support →
                (H'.deleteEdges {e}).Reachable c d := by
              intro c d q0 hd hc_not
              induction q0 with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x y z hxy' q0 ih0 =>
                subst hd
                have hx_ne : x ≠ u := fun h => hc_not (h ▸ SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hxy' q0))
                have hy_ne : y ≠ u := fun h => hc_not (by
                  rw [SimpleGraph.Walk.support_cons]
                  exact List.mem_cons.2 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support q0)))
                have hxy_del : (H'.deleteEdges {e}).Adj x y := by
                  rw [SimpleGraph.deleteEdges_adj]
                  refine ⟨hxy', fun h => ?_⟩
                  rw [he_eq] at h
                  rcases Sym2.eq_iff.1 h with ⟨_, hy⟩ | ⟨hx, _⟩
                  · exact hy_ne hy
                  · exact hx_ne hx
                exact (SimpleGraph.Adj.reachable hxy_del).trans
                  (ih0 rfl (fun hm => hc_not (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons.2 (Or.inr hm))))
            have hq'_v : ∀ {c : V} (q0 : H'.Walk c m), c = v → q0.length ≤ n →
                H.dist u m ≤ q0.length + 1 := by
              intro c q0 hc hlen0
              subst hc
              have hu_supp : u ∈ q0.support := by
                by_contra hnot
                exact hsep_del_vm (hq'_del q0 rfl hnot)
              let q'' := q0.dropUntil u hu_supp
              have hlen'' : q''.length ≤ n :=
                le_trans (SimpleGraph.Walk.length_dropUntil_le_length q0 hu_supp) hlen0
              have hres := ih u q'' hlen'' (SimpleGraph.Reachable.refl u)
              dsimp only [q''] at hres
              exact le_trans hres (by
                have h1 := SimpleGraph.Walk.length_dropUntil_le_length q0 hu_supp
                omega)
            have h1 := hq'_v q' ha_u.2 (by omega)
            rw [← ha_u.1] at h1
            exact h1
          · have hxy_del : (H'.deleteEdges {e}).Adj a b := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hxy, fun h => heab (by simpa using h)⟩
            have hb : (H'.deleteEdges {e}).Reachable u b := ha.trans (SimpleGraph.Adj.reachable hxy_del)
            have hres := ih b q' (by omega) hb
            have hb_m : H.Reachable b m := (hb.mono hsub).symm.trans hm_u
            obtain ⟨p, hp⟩ := hb_m.exists_walk_length_eq_dist
            calc H.dist a m ≤ (SimpleGraph.Walk.cons (hsub hxy_del) p).length := SimpleGraph.dist_le _
              _ = H.dist b m + 1 := by simp [hp]
              _ ≤ q'.length + 1 := Nat.add_le_add_right hres 1
    rw [← hq]
    exact hstrong q.length u q le_rfl (SimpleGraph.Reachable.refl u)
  have hu_eq : H'.dist u m = H.dist u m := le_antisymm hle1 hle2
  have hv_le : H'.dist v m ≤ H'.dist u m + 1 := by
    have hu_m' : H'.Reachable u m := hu_del_m.mono (fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1)
    obtain ⟨p, hp⟩ := hu_m'.exists_walk_length_eq_dist
    calc H'.dist v m ≤ (SimpleGraph.Walk.cons he_adj p).length := SimpleGraph.dist_le _
      _ = H'.dist u m + 1 := by simp [hp]
  have hv_ge : H'.dist u m + 1 ≤ H'.dist v m := by
    have hv_reach : H'.Reachable v m :=
      (SimpleGraph.Adj.reachable he_adj).trans (hu_del_m.mono (fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1))
    obtain ⟨q, hq⟩ := hv_reach.exists_walk_length_eq_dist
    have huses_u : ∀ {a b : V} (q : H'.Walk a b), b = m → ¬ (H'.deleteEdges {e}).Reachable a b →
        ∃ q'' : H'.Walk u b, q''.length + 1 ≤ q.length := by
      intro a b q hb hna
      induction q with
      | nil => exact absurd (SimpleGraph.Reachable.refl _) hna
      | @cons x y z hxy q' ih =>
        subst hb
        by_cases hexy : s(x, y) = e
        · rcases Sym2.eq_iff.1 (hexy.trans he_eq) with ⟨_, hyu⟩ | ⟨_, hyv⟩
          · rw [← hyu]; exact ⟨q', by simp⟩
          · obtain ⟨q'', hlen''⟩ := ih rfl (by rw [hyv]; exact hsep_del_vm)
            exact ⟨q'', by simp only [SimpleGraph.Walk.length_cons]; omega⟩
        · have hxy_del : (H'.deleteEdges {e}).Adj x y := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hxy, fun h => hexy (by simpa using h)⟩
          have hny : ¬ (H'.deleteEdges {e}).Reachable y z :=
            fun hy => hna ((SimpleGraph.Adj.reachable hxy_del).trans hy)
          obtain ⟨q'', hlen''⟩ := ih rfl hny
          exact ⟨q'', by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    obtain ⟨q'', hlen''⟩ := huses_u q rfl hsep_del_vm
    have hdl : H'.dist u m ≤ q''.length := SimpleGraph.dist_le q''
    calc H'.dist u m + 1 ≤ q''.length + 1 := Nat.add_le_add_right hdl 1
      _ ≤ q.length := hlen''
      _ = H'.dist v m := hq
  exact ⟨hu_eq, le_antisymm (hu_eq ▸ hv_le) (hu_eq ▸ hv_ge)⟩

end OrderedHelpers

end Lemma16Helpers

open TwoChoicesSuffice.KOut in
private noncomputable def wS_16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V → Fin 2 → V) (S : Finset V) : ℝ :=
  if ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b then
    (numColorings 9 ((prefixGraph G σ 1).induce {x : V | x ∉ S}) : ℝ) /
      (numColorings 10 (prefixGraph G σ 1) : ℝ)
  else 0

open TwoChoicesSuffice.KOut in
private lemma wS_16_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : V → Fin 2 → V) (S : Finset V) : 0 ≤ wS_16 G σ S := by
  dsimp only [wS_16]; split_ifs <;> positivity

open TwoChoicesSuffice.KOut in
private lemma expect_eq_sum_16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : (V → Fin 2 → V) → Finset V → ℝ) :
    markedExpect G f =
      (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * f σ S) / ((outcomes G 2).card : ℝ) := by
  unfold markedExpect
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hfib : ∑ c ∈ properColorings 10 (prefixGraph G σ 1), f σ (zeroSet c) =
      ∑ S : Finset V,
        (((properColorings 10 (prefixGraph G σ 1)).filter (fun c => zeroSet c = S)).card : ℝ) * f σ S := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    simp
  rw [hfib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  have hcz : ((properColorings 10 (prefixGraph G σ 1)).filter (fun c => zeroSet c = S)).card =
      if ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b then
        numColorings 9 ((prefixGraph G σ 1).induce {x : V | x ∉ S})
      else 0 := by
    convert Lemma16Helpers.card_properColorings_zeroSet (prefixGraph G σ 1) S
  rw [hcz]
  dsimp only [wS_16]
  split_ifs <;> ring

private lemma real_half_mul_bound {b b' c c' : ℝ}
    (_hb_nn : 0 ≤ b) (_hc_nn : 0 ≤ c) (hb'0 : 0 ≤ b') (hc'0 : 0 ≤ c')
    (hb : b ≤ (9 / 8 : ℝ) * b') (hc : c ≤ (81 / 80 : ℝ) * c') :
    (1 / 2 : ℝ) * (b * c) ≤ (4 / 7 : ℝ) * (b' * c') := by
  calc (1 / 2 : ℝ) * (b * c)
      ≤ (1 / 2 : ℝ) * (((9 / 8 : ℝ) * b') * ((81 / 80 : ℝ) * c')) := by
        gcongr
    _ = (729 / 1280 : ℝ) * (b' * c') := by ring
    _ ≤ (4 / 7 : ℝ) * (b' * c') := by
        have hnn : 0 ≤ b' * c' := mul_nonneg hb'0 hc'0
        linarith

open TwoChoicesSuffice.KOut in
set_option maxHeartbeats 1600000 in
private lemma main_bound_16 {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (j : ℕ)
    (Q : Finset V → V → V → Prop)
    (hQ_all : ∀ S u v, Q S u v → Allowed S u v)
    (cS cU cInt : ℝ) (hcS_nn : 0 ≤ cS)
    (hcS : ∀ S u v, Q S u v → v ∈ S → (81 / 80 : ℝ) ≤ cS ∧ (81 / 80 : ℝ) ≤ cInt)
    (hcU : (4 / 7 : ℝ) ≤ cU ∧ (4 / 7 : ℝ) ≤ cInt) :
    (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S *
      (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Q S u v) : ℝ)) ≤
    cInt * (Fintype.card V : ℝ) * ((outcomes G 2).card : ℝ) +
      cS * (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (markedDepth G σ S (j + 1) : ℝ)) +
      cU * (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (unmarkedDepth G σ S (j + 1) : ℝ)) := by
  let wS := wS_16 G
  have hwS_nn : ∀ σ S, 0 ≤ wS σ S := wS_16_nonneg G
  have hsum_wS : ∀ σ ∈ outcomes G 2, ∑ S : Finset V, wS σ S = 1 := by
    intro σ hσ
    have hZ_pos : (0 : ℝ) < (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
      unfold numColorings
      exact Nat.cast_pos.2 (Finset.Nonempty.card_pos (properColorings_prefixOne_nonempty G σ))
    have hcard : ∑ S : Finset V,
        (((properColorings 10 (prefixGraph G σ 1)).filter (fun c => zeroSet c = S)).card : ℝ) =
        (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
      have hnat : ∑ S : Finset V,
          ((properColorings 10 (prefixGraph G σ 1)).filter (fun c => zeroSet c = S)).card =
          numColorings 10 (prefixGraph G σ 1) := by
        unfold numColorings
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        simp
      exact_mod_cast hnat
    have hterm : ∀ S : Finset V, wS σ S =
        (((properColorings 10 (prefixGraph G σ 1)).filter (fun c => zeroSet c = S)).card : ℝ) /
          (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
      intro S
      have hcz : ((properColorings 10 (prefixGraph G σ 1)).filter (fun c => zeroSet c = S)).card =
          if ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b then
            numColorings 9 ((prefixGraph G σ 1).induce {x : V | x ∉ S})
          else 0 := by
        convert Lemma16Helpers.card_properColorings_zeroSet (prefixGraph G σ 1) S
      rw [hcz]
      dsimp only [wS, wS_16]
      split_ifs
      · convert rfl
      · simp [zero_div]
    simp_rw [hterm, ← Finset.sum_div, hcard, div_self hZ_pos.ne']
  -- Crossing edge owner designation: for any `e ∈ crossingEdges G B`, unique `(u, v)` with `CompLower w B v u`.
  have hdesig : ∀ (σ : V → Fin 2 → V) (S : Finset V), ∀ e ∈ crossingEdges G (baseGraph G σ S),
      ∃! p : V × V, e = s(p.1, p.2) ∧
        CompLower (relDeg G σ S) (baseGraph G σ S) p.2 p.1 := by
    intro σ S e he
    obtain ⟨heG, hsep⟩ := (Lemma16Helpers.mem_crossingEdges_iff_16 G _ e).1 he
    rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
    have hne_ab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 heG)
    have hsep_ab : ¬ (baseGraph G σ S).Reachable a b := hsep a b rfl
    have hne_rk : rankKey (relDeg G σ S) (leader (relDeg G σ S) (baseGraph G σ S) a) ≠
        rankKey (relDeg G σ S) (leader (relDeg G σ S) (baseGraph G σ S) b) := by
      intro heq
      have hlea : leader (relDeg G σ S) (baseGraph G σ S) a =
          leader (relDeg G σ S) (baseGraph G σ S) b := by
        have h1 := congr_arg (fun x => (ofLex x).2) heq
        simpa [rankKey] using h1
      have ha_m := Lemma16Helpers.reachable_leader_16 (relDeg G σ S) (baseGraph G σ S) a
      have hb_m := Lemma16Helpers.reachable_leader_16 (relDeg G σ S) (baseGraph G σ S) b
      exact hsep_ab (ha_m.trans (hlea ▸ hb_m.symm))
    rcases lt_or_gt_of_ne hne_rk with hlt | hgt
    · refine ⟨(b, a), ⟨Sym2.eq_swap, hlt⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨heq, hcomp⟩
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hlt (lt_asymm hcomp)
      · rfl
    · refine ⟨(a, b), ⟨rfl, hgt⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨heq, hcomp⟩
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hgt (lt_asymm hcomp)
  let getDesig (σ : V → Fin 2 → V) (S : Finset V) {e : Sym2 V}
      (he : e ∈ crossingEdges G (baseGraph G σ S)) :
      {p : V × V // e = s(p.1, p.2) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) p.2 p.1} :=
    ⟨Classical.choose (hdesig σ S e he), (Classical.choose_spec (hdesig σ S e he)).1⟩
  -- Main switching bound body
  focus
    let Src := (outcomes G 2).sigma fun σ =>
      (Finset.univ.filter (fun S : Finset V => ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b)).sigma fun S =>
        ((crossingEdges G (baseGraph G σ S)).filter fun e =>
          if he : e ∈ crossingEdges G (baseGraph G σ S) then
            let u := (getDesig σ S he).1.1
            let v := (getDesig σ S he).1.2
            depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ Q S u v
          else False).sigma fun e =>
          (Finset.univ : Finset (Fin 2)).filter fun i =>
            if he : e ∈ crossingEdges G (baseGraph G σ S) then
              (getDesig σ S he).1.2 ∈ S → i = 0
            else False
    let wt (x : (_ : V → Fin 2 → V) × (_ : Finset V) × (_ : Sym2 V) × Fin 2) : ℝ :=
      match x with
      | ⟨σ, S, e, _⟩ =>
        if he : e ∈ crossingEdges G (baseGraph G σ S) then
          if (getDesig σ S he).1.2 ∈ S then wS σ S else (1 / 2 : ℝ) * wS σ S
        else 0
    have hSrc_eq : (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS σ S *
        (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Q S u v) : ℝ)) =
        ∑ x ∈ Src, wt x := by
      dsimp only [Src]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.sum_sigma]
      have hS_split : ∑ S : Finset V, wS σ S *
          (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Q S u v) : ℝ) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b),
            wS σ S * (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Q S u v) : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun S : Finset V => ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b)]
        have hzero : ∑ S ∈ Finset.univ.filter
            (fun S : Finset V => ¬ ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b),
            wS σ S * (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Q S u v) : ℝ) = 0 := by
          apply Finset.sum_eq_zero; intro S hS
          have hnot := (Finset.mem_filter.1 hS).2
          simp [wS, wS_16, hnot]
        linarith
      rw [hS_split]
      apply Finset.sum_congr rfl; intro S _
      rw [Finset.sum_sigma]
      have hfilt_eq :
          ((crossingEdges G (baseGraph G σ S)).filter fun e =>
            if he : e ∈ crossingEdges G (baseGraph G σ S) then
              let u := (getDesig σ S he).1.1
              let v := (getDesig σ S he).1.2
              depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ Q S u v
            else False) =
          ((crossingEdges G (baseGraph G σ S)).filter fun e =>
            ∃ u v, e = s(u, v) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v u ∧
              depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ Q S u v) := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨he, hcond⟩
          rw [dif_pos he] at hcond
          exact ⟨he, (getDesig σ S he).1.1, (getDesig σ S he).1.2,
            (getDesig σ S he).2.1, (getDesig σ S he).2.2, hcond.1, hcond.2⟩
        · rintro ⟨he, u, v, heq, hcl, hd, hQ⟩
          refine ⟨he, ?_⟩
          rw [dif_pos he]
          have hp_eq : (getDesig σ S he).1 = (u, v) :=
            (hdesig σ S e he).unique (getDesig σ S he).2 ⟨heq, hcl⟩
          rw [hp_eq]
          exact ⟨hd, hQ⟩
      unfold ownedCount
      rw [← hfilt_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e he
      have he_cross : e ∈ crossingEdges G (baseGraph G σ S) := (Finset.mem_filter.1 he).1
      simp only [Nat.cast_one, mul_one, wt, dif_pos he_cross]
      rw [Finset.sum_filter]
      by_cases hvS : (getDesig σ S he_cross).1.2 ∈ S
      · rw [Fin.sum_univ_two]
        simp [hvS]
      · rw [Fin.sum_univ_two]
        simp [hvS]; ring
    -- Define the switch map `sw : Src → (V → Fin 2 → V) × Finset V × Sym2 V × V`
    let sw (x : (_ : V → Fin 2 → V) × (_ : Finset V) × (_ : Sym2 V) × Fin 2) :
        (_ : V → Fin 2 → V) × (_ : Finset V) × (_ : Sym2 V) × V :=
      match x with
      | ⟨σ, S, e, i⟩ =>
        if he : e ∈ crossingEdges G (baseGraph G σ S) then
          let u := (getDesig σ S he).1.1
          let v := (getDesig σ S he).1.2
          ⟨Function.update σ v (Function.update (σ v) i u), S, e, σ v i⟩
        else ⟨σ, S, e, e.out.1⟩
    -- Prove properties of `sw x` for every `x ∈ Src`
    have hsw_prop : ∀ x ∈ Src, ∃ (σ : V → Fin 2 → V) (S : Finset V) (e : Sym2 V) (i : Fin 2)
        (he : e ∈ crossingEdges G (baseGraph G σ S)),
        x = ⟨σ, S, e, i⟩ ∧
        let u := (getDesig σ S he).1.1
        let v := (getDesig σ S he).1.2
        let σ' := Function.update σ v (Function.update (σ v) i u)
        let B := baseGraph G σ S
        let B' := baseGraph G σ' S
        let z := σ v i
        σ' ∈ outcomes G 2 ∧
        (∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ' 1).Adj a b) ∧
        e ∈ bridges B' ∧
        ((B'.deleteEdges {e}).Reachable u (leader (relDeg G σ' S) B' v) ∧
          ¬ (B'.deleteEdges {e}).Reachable v (leader (relDeg G σ' S) B' v)) ∧
        depth (relDeg G σ' S) B' v = j + 1 ∧
        relDeg G σ' S = relDeg G σ S ∧
        (v ∈ S → i = 0 ∧ wt x ≤ (81 / 80 : ℝ) * wS σ' S) ∧
        (v ∉ S → wt x ≤ (4 / 7 : ℝ) * wS σ' S) ∧
        (B'.Reachable v z → (B'.deleteEdges {e}).Reachable v z) ∧
        (¬ B'.Reachable v z → s(v, z) ∈ crossingEdges G B' ∧
          CompLower (relDeg G σ' S) B' z v ∧ Allowed S v z) := by
      rintro ⟨σ, S, e, i⟩ hx
      dsimp only [Src] at hx
      rw [Finset.mem_sigma] at hx; rcases hx with ⟨hσ, hx⟩
      rw [Finset.mem_sigma] at hx; rcases hx with ⟨hS_mem, hx⟩
      have hS_indep : ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ 1).Adj a b := (Finset.mem_filter.1 hS_mem).2
      rw [Finset.mem_sigma] at hx; rcases hx with ⟨he_mem, hi_mem⟩
      rw [Finset.mem_filter] at he_mem; rcases he_mem with ⟨he_cross, hcond⟩
      rw [dif_pos he_cross] at hcond
      rcases hcond with ⟨hdepth_u, hQ_uv⟩
      rw [Finset.mem_filter] at hi_mem
      have hi_cond : (getDesig σ S he_cross).1.2 ∈ S → i = 0 := by
        simpa [dif_pos he_cross] using hi_mem.2
      set u := (getDesig σ S he_cross).1.1
      set v := (getDesig σ S he_cross).1.2
      have he_eq : e = s(u, v) := (getDesig σ S he_cross).2.1
      have he_swap : e = s(v, u) := he_eq.trans Sym2.eq_swap
      have hcl : CompLower (relDeg G σ S) (baseGraph G σ S) v u := (getDesig σ S he_cross).2.2
      have heG : e ∈ G.edgeFinset := (Lemma16Helpers.mem_crossingEdges_iff_16 G _ e).1 he_cross |>.1
      have hadjG : G.Adj v u := by
        have h := heG; rw [he_swap, SimpleGraph.mem_edgeFinset] at h; exact h
      have hsep_B : ¬ (baseGraph G σ S).Reachable v u :=
        (Lemma16Helpers.mem_crossingEdges_iff_16 G _ e).1 he_cross |>.2 v u he_swap
      let σ' := Function.update σ v (Function.update (σ v) i u)
      let B := baseGraph G σ S
      let B' := baseGraph G σ' S
      let z := σ v i
      have hσ' : σ' ∈ outcomes G 2 := by
        rw [Lemma16Helpers.mem_outcomes_iff_16] at hσ ⊢
        intro a k
        by_cases hav : a = v
        · subst hav; dsimp only [σ']; rw [Function.update_self]
          by_cases hki : k = i
          · subst hki; rw [Function.update_self]; exact Lemma16Helpers.mem_choiceSet_of_adj_16 G hadjG
          · rw [Function.update_of_ne hki]; exact hσ v k
        · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a k
      have hres' : reserved σ' S = reserved σ S := by
        ext a
        simp only [Lemma16Helpers.mem_reserved_iff_16]
        by_cases hav : a = v
        · subst hav
          by_cases hvS : v ∈ S
          · have hi0 : i = 0 := hi_cond hvS
            have h1_ne : (1 : Fin 2) ≠ i := by rw [hi0]; decide
            dsimp only [σ']; rw [Function.update_self, Function.update_of_ne h1_ne]
          · simp [hvS]
        · dsimp only [σ']; rw [Function.update_of_ne hav]
      have hrel' : relDeg G σ' S = relDeg G σ S := by
        ext a; simp only [relDeg]; rw [hres']
      have hsub_del : B'.deleteEdges {e} ≤ B := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        rcases hab with ⟨⟨hadj_ab, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩⟩, hne_e⟩
        · by_cases hav : a = v
          · subst hav; dsimp only [σ'] at heq; rw [Function.update_self] at heq
            by_cases hki : k = i
            · subst hki; rw [Function.update_self] at heq
              exfalso; apply hne_e; rw [he_swap, ← heq]; exact rfl
            · rw [Function.update_of_ne hki] at heq
              refine ⟨hadj_ab, Or.inl ⟨k, ?_, heq⟩⟩
              rcases hk with h0 | ⟨h1, hvS⟩
              · exact Or.inl h0
              · exact Or.inr ⟨h1, hvS⟩
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq
            exact ⟨hadj_ab, Or.inl ⟨k, hk, heq⟩⟩
        · by_cases hbv : b = v
          · subst hbv; dsimp only [σ'] at heq; rw [Function.update_self] at heq
            by_cases hki : k = i
            · subst hki; rw [Function.update_self] at heq
              exfalso; apply hne_e; rw [he_swap, ← heq, Sym2.eq_swap]; exact rfl
            · rw [Function.update_of_ne hki] at heq
              exact ⟨hadj_ab, Or.inr ⟨k, hk, heq⟩⟩
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq
            exact ⟨hadj_ab, Or.inr ⟨k, hk, heq⟩⟩
      have he_in_B' : e ∈ B'.edgeFinset := by
        rw [he_swap, SimpleGraph.mem_edgeFinset]
        refine ⟨hadjG, Or.inl ⟨i, ?_, by dsimp only [σ']; rw [Function.update_self, Function.update_self]⟩⟩
        fin_cases i
        · exact Or.inl rfl
        · refine Or.inr ⟨rfl, fun hvS => ?_⟩
          exact absurd (hi_cond hvS) (by decide)
      have hcomp_adj : ∀ a b, B.Reachable u a → B.Reachable u b → B.Adj a b → (B'.deleteEdges {e}).Adj a b := by
        intro a b ha hb hab
        have hav : a ≠ v := fun h => hsep_B (h ▸ ha.symm)
        have hbv : b ≠ v := fun h => hsep_B (h ▸ hb.symm)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨?_, fun h => ?_⟩
        · rcases hab with ⟨hadj_ab, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩⟩
          · exact ⟨hadj_ab, Or.inl ⟨k, hk, by dsimp only [σ']; rw [Function.update_of_ne hav]; exact heq⟩⟩
          · exact ⟨hadj_ab, Or.inr ⟨k, hk, by dsimp only [σ']; rw [Function.update_of_ne hbv]; exact heq⟩⟩
        · rw [he_swap] at h
          rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
      have hcomp_u : ∀ x, B.Reachable u x → (B'.deleteEdges {e}).Reachable u x := by
        intro x hx
        obtain ⟨q⟩ := hx
        have hq : ∀ {a b : V} (q : B.Walk a b), B.Reachable u a → (B'.deleteEdges {e}).Reachable a b := by
          intro a b q ha
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy q' ih =>
            have hy : B.Reachable u y := ha.trans (SimpleGraph.Adj.reachable hxy)
            exact (SimpleGraph.Adj.reachable (hcomp_adj x y ha hy hxy)).trans (ih hy)
        exact hq q (SimpleGraph.Reachable.refl u)
      have hsep_del_vu : ¬ (B'.deleteEdges {e}).Reachable v u := fun hr => hsep_B (hr.mono hsub_del)
      have he_br : e ∈ bridges B' := by
        rw [Lemma16Helpers.mem_bridges_iff_16]
        refine ⟨he_in_B', ?_⟩
        rw [he_swap, SimpleGraph.isBridge_iff]
        simpa [← he_swap, SimpleGraph.mem_edgeFinset.1 he_in_B'] using hsep_del_vu
      have hsplit_B' : ∀ {a b : V} (q : B'.Walk a b),
          ((B'.deleteEdges {e}).Reachable u a ∨ (B'.deleteEdges {e}).Reachable v a) →
          ((B'.deleteEdges {e}).Reachable u b ∨ (B'.deleteEdges {e}).Reachable v b) := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons x0 y0 z0 hxy _ ih =>
          apply ih
          by_cases hexy : s(x0, y0) = e
          · rcases Sym2.eq_iff.1 (hexy.trans he_swap) with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inl (SimpleGraph.Reachable.refl u)
            · exact Or.inr (SimpleGraph.Reachable.refl v)
          · have hxy_del : (B'.deleteEdges {e}).Adj x0 y0 := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hxy, fun h => hexy (by simpa using h)⟩
            rcases ha with ha | ha
            · exact Or.inl (ha.trans (SimpleGraph.Adj.reachable hxy_del))
            · exact Or.inr (ha.trans (SimpleGraph.Adj.reachable hxy_del))
      have hm_u_B' : B'.Reachable u (leader (relDeg G σ S) B u) :=
        (hcomp_u _ (Lemma16Helpers.reachable_leader_16 (relDeg G σ S) B u)).mono
          (fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1)
      have hleader_u : leader (relDeg G σ' S) B' u = leader (relDeg G σ S) B u := by
        rw [hrel']
        set m_u := leader (relDeg G σ S) B u
        have hmax : ∀ x, B'.Reachable u x → rankKey (relDeg G σ S) x ≤ rankKey (relDeg G σ S) m_u := by
          intro x hx
          obtain ⟨q⟩ := hx
          rcases hsplit_B' q (Or.inl (SimpleGraph.Reachable.refl u)) with hxu | hxv
          · exact Lemma16Helpers.rankKey_le_leader_16 (relDeg G σ S) B (hxu.mono hsub_del)
          · have hle_mv : rankKey (relDeg G σ S) x ≤ rankKey (relDeg G σ S) (leader (relDeg G σ S) B v) :=
              Lemma16Helpers.rankKey_le_leader_16 (relDeg G σ S) B (hxv.mono hsub_del)
            exact le_of_lt (lt_of_le_of_lt hle_mv hcl)
        have hrk1 := Lemma16Helpers.rankKey_le_leader_16 (relDeg G σ S) B' hm_u_B'
        have hrk2 := hmax (leader (relDeg G σ S) B' u)
          (Lemma16Helpers.reachable_leader_16 (relDeg G σ S) B' u)
        have heq := le_antisymm hrk1 hrk2
        have := congr_arg (fun x => (ofLex x).2) heq
        simpa [rankKey] using this.symm
      have he_adj_B' : B'.Adj v u := by
        have := he_in_B'; rw [he_swap, SimpleGraph.mem_edgeFinset] at this; exact this
      have hleader_v : leader (relDeg G σ' S) B' v = leader (relDeg G σ S) B u := by
        rw [← hleader_u]
        exact Lemma16Helpers.leader_congr_16 (relDeg G σ' S) B' (SimpleGraph.Adj.reachable he_adj_B')
      have hbr_prop : (B'.deleteEdges {e}).Reachable u (leader (relDeg G σ' S) B' v) ∧
          ¬ (B'.deleteEdges {e}).Reachable v (leader (relDeg G σ' S) B' v) := by
        rw [hleader_v]
        have hu_m := hcomp_u (leader (relDeg G σ S) B u)
          (Lemma16Helpers.reachable_leader_16 (relDeg G σ S) B u)
        exact ⟨hu_m, fun hv_m => hsep_del_vu (hv_m.trans hu_m.symm)⟩
      have hdepth_v : depth (relDeg G σ' S) B' v = j + 1 := by
        unfold depth
        rw [hleader_v]
        have hdist := (Lemma16Helpers.dist_eq_of_deleteEdges_sub B B' e v u
          (leader (relDeg G σ S) B u) hsub_del he_in_B' he_swap hcomp_adj hsep_B
          (Lemma16Helpers.reachable_leader_16 (relDeg G σ S) B u)).2
        rw [hdist]
        exact congrArg (· + 1) hdepth_u
      have hS_indep' : ∀ a ∈ S, ∀ b ∈ S, ¬ (prefixGraph G σ' 1).Adj a b := by
        intro a ha b hb hab
        rcases hab with ⟨hadj_ab, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩⟩
        · have hk0 : k = 0 := by ext; omega
          subst hk0
          by_cases hav : a = v
          · subst hav
            by_cases hi0 : i = 0
            · dsimp only [σ'] at heq; rw [Function.update_self, hi0, Function.update_self] at heq
              subst heq
              exact (hQ_all S u v hQ_uv) ⟨hb, ha⟩
            · dsimp only [σ'] at heq; rw [Function.update_self, Function.update_of_ne (Ne.symm hi0)] at heq
              exact hS_indep v ha b hb ⟨hadj_ab, Or.inl ⟨0, by simp, heq⟩⟩
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hav] at heq
            exact hS_indep a ha b hb ⟨hadj_ab, Or.inl ⟨0, by simp, heq⟩⟩
        · have hk0 : k = 0 := by ext; omega
          subst hk0
          by_cases hbv : b = v
          · subst hbv
            by_cases hi0 : i = 0
            · dsimp only [σ'] at heq; rw [Function.update_self, hi0, Function.update_self] at heq
              subst heq
              exact (hQ_all S u v hQ_uv) ⟨ha, hb⟩
            · dsimp only [σ'] at heq; rw [Function.update_self, Function.update_of_ne (Ne.symm hi0)] at heq
              exact hS_indep a ha v hb ⟨hadj_ab, Or.inr ⟨0, by simp, heq⟩⟩
          · dsimp only [σ'] at heq; rw [Function.update_of_ne hbv] at heq
            exact hS_indep a ha b hb ⟨hadj_ab, Or.inr ⟨0, by simp, heq⟩⟩
      have hH1_le_B : prefixGraph G σ 1 ≤ B := by
        intro a b ⟨hadj_ab, h⟩
        refine ⟨hadj_ab, ?_⟩
        rcases h with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
        · exact Or.inl ⟨k, Or.inl (by omega), heq⟩
        · exact Or.inr ⟨k, Or.inl (by omega), heq⟩
      have hsep_H1 : ¬ (prefixGraph G σ 1).Reachable v u :=
        fun hr => hsep_B (hr.mono hH1_le_B)
      have hZ10_le : (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹ ≤
          (81 / 80 : ℝ) * (numColorings 10 (prefixGraph G σ' 1) : ℝ)⁻¹ := by
        by_cases hi0 : i = 0
        · exact Lemma16Helpers.cycles_ratio_le G σ σ' hσ hσ' v ⟨u, hadjG⟩
            (fun x hx => by dsimp only [σ']; rw [Function.update_of_ne hx])
            u hsep_H1 (by dsimp only [σ']; rw [Function.update_self, hi0, Function.update_self])
        · have hpref1 : prefixGraph G σ' 1 = prefixGraph G σ 1 := by
            ext a b; simp only [prefixGraph, choiceGraph]
            constructor <;> rintro ⟨hadj_ab, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩⟩ <;>
              (have hk0 : k = 0 := by ext; omega
               subst hk0)
            · refine ⟨hadj_ab, Or.inl ⟨0, by simp, ?_⟩⟩
              by_cases hav : a = v
              · subst hav; dsimp only [σ'] at heq; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)] at heq
              · dsimp only [σ'] at heq; rwa [Function.update_of_ne hav] at heq
            · refine ⟨hadj_ab, Or.inr ⟨0, by simp, ?_⟩⟩
              by_cases hbv : b = v
              · subst hbv; dsimp only [σ'] at heq; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)] at heq
              · dsimp only [σ'] at heq; rwa [Function.update_of_ne hbv] at heq
            · refine ⟨hadj_ab, Or.inl ⟨0, by simp, ?_⟩⟩
              by_cases hav : a = v
              · subst hav; dsimp only [σ']; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)]
              · dsimp only [σ']; rwa [Function.update_of_ne hav]
            · refine ⟨hadj_ab, Or.inr ⟨0, by simp, ?_⟩⟩
              by_cases hbv : b = v
              · subst hbv; dsimp only [σ']; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)]
              · dsimp only [σ']; rwa [Function.update_of_ne hbv]
          rw [hpref1]
          have hnn : 0 ≤ (numColorings 10 (prefixGraph G σ 1) : ℝ)⁻¹ := by positivity
          linarith
      have hw_S_bound : v ∈ S → i = 0 ∧ wt ⟨σ, S, e, i⟩ ≤ (81 / 80 : ℝ) * wS σ' S := by
        intro hvS
        have hi0 : i = 0 := hi_cond hvS
        refine ⟨hi0, ?_⟩
        have hHU_eq : (prefixGraph G σ 1).induce {x : V | x ∉ S} =
            (prefixGraph G σ' 1).induce {x : V | x ∉ S} := by
          ext a b
          simp only [SimpleGraph.induce_adj, prefixGraph, choiceGraph]
          constructor <;> rintro ⟨hadj_ab, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩⟩ <;>
            (have hk0 : k = 0 := by ext; omega
             subst hk0)
          · refine ⟨hadj_ab, Or.inl ⟨0, by simp, ?_⟩⟩
            have ha_ne : a.1 ≠ v := fun h => a.2 (h ▸ hvS)
            dsimp only [σ']; rwa [Function.update_of_ne ha_ne]
          · refine ⟨hadj_ab, Or.inr ⟨0, by simp, ?_⟩⟩
            have hb_ne : b.1 ≠ v := fun h => b.2 (h ▸ hvS)
            dsimp only [σ']; rwa [Function.update_of_ne hb_ne]
          · refine ⟨hadj_ab, Or.inl ⟨0, by simp, ?_⟩⟩
            have ha_ne : a.1 ≠ v := fun h => a.2 (h ▸ hvS)
            dsimp only [σ'] at heq; rwa [Function.update_of_ne ha_ne] at heq
          · refine ⟨hadj_ab, Or.inr ⟨0, by simp, ?_⟩⟩
            have hb_ne : b.1 ≠ v := fun h => b.2 (h ▸ hvS)
            dsimp only [σ'] at heq; rwa [Function.update_of_ne hb_ne] at heq
        dsimp only [wt, wS, wS_16]
        rw [dif_pos he_cross, if_pos hvS, if_pos hS_indep, if_pos hS_indep', hHU_eq]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc _ ≤ _ * ((81 / 80 : ℝ) * _) := mul_le_mul_of_nonneg_left hZ10_le (Nat.cast_nonneg _)
          _ = _ := by ring
      have hw_U_bound : v ∉ S → wt ⟨σ, S, e, i⟩ ≤ (4 / 7 : ℝ) * wS σ' S := by
        intro hv_notS
        dsimp only [wt, wS, wS_16]; dsimp only [v] at hv_notS
        rw [dif_pos he_cross, if_neg hv_notS]
        simp only [if_pos hS_indep, if_pos hS_indep']
        by_cases hi0 : i = 0
        · have hZ9_le := Lemma16Helpers.numColorings_induce_shift G σ σ' S v u hv_notS
            (fun x hx => by dsimp only [σ']; rw [Function.update_of_ne hx])
            (by dsimp only [σ']; rw [Function.update_self, hi0, Function.update_self])
            hsep_H1
          rw [div_eq_mul_inv, div_eq_mul_inv]
          refine real_half_mul_bound (Nat.cast_nonneg _) (inv_nonneg.2 (Nat.cast_nonneg _))
            (Nat.cast_nonneg _) (inv_nonneg.2 (Nat.cast_nonneg _)) ?_ hZ10_le
          convert hZ9_le
        · have hpref1 : prefixGraph G σ' 1 = prefixGraph G σ 1 := by
            ext a b; simp only [prefixGraph, choiceGraph]
            constructor <;> rintro ⟨hadj_ab, ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩⟩ <;>
              (have hk0 : k = 0 := by ext; omega
               subst hk0)
            · refine ⟨hadj_ab, Or.inl ⟨0, by simp, ?_⟩⟩
              by_cases hav : a = v
              · subst hav; dsimp only [σ'] at heq; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)] at heq
              · dsimp only [σ'] at heq; rwa [Function.update_of_ne hav] at heq
            · refine ⟨hadj_ab, Or.inr ⟨0, by simp, ?_⟩⟩
              by_cases hbv : b = v
              · subst hbv; dsimp only [σ'] at heq; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)] at heq
              · dsimp only [σ'] at heq; rwa [Function.update_of_ne hbv] at heq
            · refine ⟨hadj_ab, Or.inl ⟨0, by simp, ?_⟩⟩
              by_cases hav : a = v
              · subst hav; dsimp only [σ']; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)]
              · dsimp only [σ']; rwa [Function.update_of_ne hav]
            · refine ⟨hadj_ab, Or.inr ⟨0, by simp, ?_⟩⟩
              by_cases hbv : b = v
              · subst hbv; dsimp only [σ']; rwa [Function.update_self, Function.update_of_ne (Ne.symm hi0)]
              · dsimp only [σ']; rwa [Function.update_of_ne hbv]
          rw [hpref1]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hadj_B_vz : B.Adj v z := by
        have hmem_z := (Lemma16Helpers.mem_outcomes_iff_16 G 2 σ).1 hσ v i
        have hadjG_vz := Lemma16Helpers.adj_of_mem_choiceSet_of_adj_16 G hmem_z hadjG
        refine ⟨hadjG_vz, Or.inl ⟨i, ?_, rfl⟩⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, fun hvS => absurd (hi_cond hvS) (by decide)⟩
      have hreach_z : B'.Reachable v z → (B'.deleteEdges {e}).Reachable v z := by
        intro hrz
        obtain ⟨q⟩ := hrz
        rcases hsplit_B' q (Or.inr (SimpleGraph.Reachable.refl v)) with hzu | hzv
        · exfalso
          have hB_uz : B.Reachable u z := hzu.mono hsub_del
          exact hsep_B ((SimpleGraph.Adj.reachable hadj_B_vz).trans hB_uz.symm)
        · exact hzv
      have hres_z : ¬ B'.Reachable v z →
          s(v, z) ∈ crossingEdges G B' ∧ CompLower (relDeg G σ' S) B' z v ∧ Allowed S v z := by
        intro hnot_rz
        have hvz_cross : s(v, z) ∈ crossingEdges G B' := by
          rw [Lemma16Helpers.mem_crossingEdges_iff_16]
          refine ⟨SimpleGraph.mem_edgeFinset.2 hadj_B_vz.1, ?_⟩
          intro a b hab
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot_rz
          · exact fun h => hnot_rz h.symm
        have hcl_vz : CompLower (relDeg G σ' S) B' z v := by
          have hz_comp_sub : ∀ x, B'.Reachable z x → B.Reachable v x := by
            intro x hzx
            have hzx_del : (B'.deleteEdges {e}).Reachable z x := by
              obtain ⟨q⟩ := hzx
              have hq : ∀ {a b : V} (q : B'.Walk a b), ¬ B'.Reachable v a →
                  (B'.deleteEdges {e}).Reachable a b := by
                intro a b q ha
                induction q with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons x0 y0 z0 hxy q' ih =>
                  have hy : ¬ B'.Reachable v y0 := fun h => ha (h.trans (SimpleGraph.Adj.reachable hxy.symm))
                  have hx_ne : x0 ≠ v := fun h => ha (by rw [h])
                  have hxy_del : (B'.deleteEdges {e}).Adj x0 y0 := by
                    rw [SimpleGraph.deleteEdges_adj]
                    refine ⟨hxy, fun h => ?_⟩
                    rw [he_swap] at h
                    rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨_, rfl⟩
                    · exact hx_ne rfl
                    · exact hy (SimpleGraph.Reachable.refl v)
                  exact (SimpleGraph.Adj.reachable hxy_del).trans (ih hy)
              exact hq q hnot_rz
            exact (SimpleGraph.Adj.reachable hadj_B_vz).trans (hzx_del.mono hsub_del)
          have hrk_z := hz_comp_sub (leader (relDeg G σ' S) B' z)
            (Lemma16Helpers.reachable_leader_16 (relDeg G σ' S) B' z)
          have h1 := Lemma16Helpers.rankKey_le_leader_16 (relDeg G σ S) B hrk_z
          unfold CompLower
          rw [hleader_v]
          rw [hrel'] at h1 ⊢
          exact lt_of_le_of_lt h1 hcl
        have hall_vz : Allowed S v z := by
          intro ⟨hvS, hzS⟩
          have hi0 : i = 0 := hi_cond hvS
          have hmem_z := (Lemma16Helpers.mem_outcomes_iff_16 G 2 σ).1 hσ v i
          have hadjG_vz := Lemma16Helpers.adj_of_mem_choiceSet_of_adj_16 G hmem_z hadjG
          exact hS_indep v hvS z hzS ⟨hadjG_vz, Or.inl ⟨0, by simp, by rw [← hi0]⟩⟩
        exact ⟨hvz_cross, hcl_vz, hall_vz⟩
      refine ⟨σ, S, e, i, he_cross, rfl, hσ', hS_indep', he_br, hbr_prop, hdepth_v, hrel',
        hw_S_bound, hw_U_bound, hreach_z, hres_z⟩
    -- Injectivity of `sw` on `Src`
    have hsw_inj : ∀ x₁ ∈ Src, ∀ x₂ ∈ Src, sw x₁ = sw x₂ → x₁ = x₂ := by
      rintro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨σ₁, S₁, e₁, i₁, he1, rfl, _, _, _, _, _, _, hwS1, _, _, _⟩ := hsw_prop x₁ hx₁
      obtain ⟨σ₂, S₂, e₂, i₂, he2, rfl, _, _, _, _, _, _, hwS2, _, _, _⟩ := hsw_prop x₂ hx₂
      dsimp only [sw] at heq
      rw [dif_pos he1, dif_pos he2] at heq
      have hσ_upd := (Sigma.mk.inj heq).1
      have hr1 := eq_of_heq (Sigma.mk.inj heq).2
      have hS_eq : S₁ = S₂ := (Sigma.mk.inj hr1).1
      have hr2 := eq_of_heq (Sigma.mk.inj hr1).2
      have he_eq : e₁ = e₂ := (Sigma.mk.inj hr2).1
      have hz_eq : σ₁ (getDesig σ₁ S₁ he1).1.2 i₁ = σ₂ (getDesig σ₂ S₂ he2).1.2 i₂ :=
        eq_of_heq (Sigma.mk.inj hr2).2
      subst hS_eq he_eq
      have hv_eq : (getDesig σ₁ S₁ he1).1.2 = (getDesig σ₂ S₁ he2).1.2 := by
        obtain ⟨_, _, _, _, hwe1, heq1, _, _, _, hbr1, _, _, _, _, _, _⟩ := hsw_prop ⟨σ₁, S₁, e₁, i₁⟩ hx₁
        obtain ⟨_, _, _, _, hwe2, heq2, _, _, _, hbr2, _, _, _, _, _, _⟩ := hsw_prop ⟨σ₂, S₁, e₁, i₂⟩ hx₂
        rcases heq1 with ⟨rfl, rfl, rfl, rfl⟩
        rcases heq2 with ⟨rfl, rfl, rfl, rfl⟩
        rw [Subsingleton.elim hwe1 he1] at hbr1
        rw [Subsingleton.elim hwe2 he2] at hbr2
        rcases Sym2.eq_iff.1 ((getDesig σ₁ S₁ he1).2.1.symm.trans (getDesig σ₂ S₁ he2).2.1) with
          ⟨_, hv_eq⟩ | ⟨huv1, huv2⟩
        · exact hv_eq
        · exfalso
          rw [← hσ_upd, ← huv1, ← huv2] at hbr2
          set σ' := Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
            (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1)
          set w' := relDeg G σ' S₁
          set B' := baseGraph G σ' S₁
          have huv_reach : B'.Reachable (getDesig σ₁ S₁ he1).1.1 (getDesig σ₁ S₁ he1).1.2 :=
            (hbr1.1.mono (SimpleGraph.deleteEdges_le {e₁})).trans
              (Lemma16Helpers.reachable_leader_16 w' B' _).symm
          have hle1 := Lemma16Helpers.rankKey_le_leader_16 w' B'
            (huv_reach.trans (Lemma16Helpers.reachable_leader_16 w' B' _))
          have hle2 := Lemma16Helpers.rankKey_le_leader_16 w' B'
            (huv_reach.symm.trans (Lemma16Helpers.reachable_leader_16 w' B' _))
          have hlead_eq : leader w' B' (getDesig σ₁ S₁ he1).1.1 =
              leader w' B' (getDesig σ₁ S₁ he1).1.2 := by
            simpa [rankKey] using congr_arg (fun x => (ofLex x).2) (le_antisymm hle2 hle1)
          rw [hlead_eq] at hbr2
          exact hbr1.2 hbr2.1
      have hi_eq : i₁ = i₂ := by
        by_cases hvS : (getDesig σ₁ S₁ he1).1.2 ∈ S₁
        · exact (hwS1 hvS).1.trans (hwS2 (hv_eq ▸ hvS)).1.symm
        · by_contra hine
          have hu_eq : (getDesig σ₁ S₁ he1).1.1 = (getDesig σ₂ S₁ he2).1.1 := by
            rcases Sym2.eq_iff.1 ((getDesig σ₁ S₁ he1).2.1.symm.trans (getDesig σ₂ S₁ he2).2.1) with
              ⟨hu_eq, _⟩ | ⟨huv1, huv2⟩
            · exact hu_eq
            · exfalso
              have hG1 := ((Lemma16Helpers.mem_crossingEdges_iff_16 G _ e₁).1 he1).1
              rw [(getDesig σ₁ S₁ he1).2.1, SimpleGraph.mem_edgeFinset] at hG1
              exact G.ne_of_adj hG1 (huv1.trans hv_eq.symm)
          have hσ'_v_i2 : Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
              (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1)
              (getDesig σ₁ S₁ he1).1.2 i₂ = (getDesig σ₁ S₁ he1).1.1 := by
            rw [hσ_upd, hv_eq, Function.update_self, Function.update_self, hu_eq]
          rw [Function.update_self, Function.update_of_ne (Ne.symm hine)] at hσ'_v_i2
          have hadj_B : (baseGraph G σ₁ S₁).Adj (getDesig σ₁ S₁ he1).1.2 (getDesig σ₁ S₁ he1).1.1 := by
            have hG1 := ((Lemma16Helpers.mem_crossingEdges_iff_16 G _ e₁).1 he1).1
            rw [(getDesig σ₁ S₁ he1).2.1, SimpleGraph.mem_edgeFinset] at hG1
            have hσ_mem := (Lemma16Helpers.mem_outcomes_iff_16 G 2 σ₁).1 (Finset.mem_sigma.1 hx₁).1
              (getDesig σ₁ S₁ he1).1.2 i₂
            have hadjG := Lemma16Helpers.adj_of_mem_choiceSet_of_adj_16 G hσ_mem hG1.symm
            refine ⟨hσ'_v_i2 ▸ hadjG, Or.inl ⟨i₂, ?_, hσ'_v_i2⟩⟩
            fin_cases i₂
            · exact Or.inl rfl
            · exact Or.inr ⟨rfl, hvS⟩
          exact ((Lemma16Helpers.mem_crossingEdges_iff_16 G _ e₁).1 he1).2 _ _
            ((getDesig σ₁ S₁ he1).2.1.trans Sym2.eq_swap) (SimpleGraph.Adj.reachable hadj_B)
      subst hi_eq
      have hσ_eq : σ₁ = σ₂ := by
        funext a k
        by_cases hav : a = (getDesig σ₁ S₁ he1).1.2
        · subst hav
          by_cases hki : k = i₁
          · subst hki; rwa [← hv_eq] at hz_eq
          · have := congr_fun (congr_fun hσ_upd (getDesig σ₁ S₁ he1).1.2) k
            rwa [Function.update_self, Function.update_of_ne hki, ← hv_eq,
              Function.update_self, Function.update_of_ne hki] at this
        · have hav2 : a ≠ (getDesig σ₂ S₁ he2).1.2 := hv_eq ▸ hav
          have := congr_fun (congr_fun hσ_upd a) k
          rwa [Function.update_of_ne hav, Function.update_of_ne hav2] at this
      subst hσ_eq; rfl
    let isInt (x : (_ : V → Fin 2 → V) × (_ : Finset V) × (_ : Sym2 V) × Fin 2) : Prop :=
      match x with
      | ⟨σ, S, e, i⟩ =>
        if he : e ∈ crossingEdges G (baseGraph G σ S) then
          let u := (getDesig σ S he).1.1
          let v := (getDesig σ S he).1.2
          let σ' := Function.update σ v (Function.update (σ v) i u)
          (baseGraph G σ' S).Reachable v (σ v i)
        else False
    let SrcInt := Src.filter isInt
    let SrcRes := Src.filter (fun x => ¬ isInt x)
    have hsplit_src : ∑ x ∈ Src, wt x = ∑ x ∈ SrcInt, wt x + ∑ x ∈ SrcRes, wt x := by
      rw [← Finset.sum_filter_add_sum_filter_not Src isInt]
    have hInt_le : ∑ x ∈ SrcInt, wt x ≤ cInt * (Fintype.card V : ℝ) * ((outcomes G 2).card : ℝ) := by
      let IntTgt := (outcomes G 2).sigma fun σ' =>
        (Finset.univ : Finset (Finset V)).sigma fun _S => (Finset.univ : Finset V)
      let fInt (x : (_ : V → Fin 2 → V) × (_ : Finset V) × (_ : Sym2 V) × Fin 2) :
          (_ : V → Fin 2 → V) × (_ : Finset V) × V :=
        ⟨(sw x).1, (sw x).2.1, (sw x).2.2.2⟩
      have hfInt_mem : ∀ x ∈ SrcInt, fInt x ∈ IntTgt := by
        intro x hx
        have hx' := (Finset.mem_filter.1 hx).1
        obtain ⟨σ, S, e, i, he, rfl, hσ', _, _, _, _, _, _, _, _, _⟩ := hsw_prop x hx'
        dsimp only [fInt, sw]; rw [dif_pos he]
        exact Finset.mem_sigma.2 ⟨hσ', Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      have hfInt_inj : ∀ x₁ ∈ SrcInt, ∀ x₂ ∈ SrcInt, fInt x₁ = fInt x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hx₁' := (Finset.mem_filter.1 hx₁).1
        have hx₂' := (Finset.mem_filter.1 hx₂).1
        have hi₁ := (Finset.mem_filter.1 hx₁).2
        have hi₂ := (Finset.mem_filter.1 hx₂).2
        obtain ⟨σ₁, S₁, e₁, i₁, he1, rfl, _, _, _, hbp1, hdep1, _, _, _, hrz1, _⟩ := hsw_prop x₁ hx₁'
        obtain ⟨σ₂, S₂, e₂, i₂, he2, rfl, _, _, _, hbp2, hdep2, _, _, _, hrz2, _⟩ := hsw_prop x₂ hx₂'
        dsimp only [fInt, sw] at heq
        rw [dif_pos he1, dif_pos he2] at heq
        have hσ_eq : Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
            (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1) =
            Function.update σ₂ (getDesig σ₂ S₂ he2).1.2
            (Function.update (σ₂ (getDesig σ₂ S₂ he2).1.2) i₂ (getDesig σ₂ S₂ he2).1.1) :=
          (Sigma.mk.inj heq).1
        have hr1 := eq_of_heq (Sigma.mk.inj heq).2
        have hS_eq : S₁ = S₂ := (Sigma.mk.inj hr1).1
        have hz_eq : σ₁ (getDesig σ₁ S₁ he1).1.2 i₁ = σ₂ (getDesig σ₂ S₂ he2).1.2 i₂ :=
          eq_of_heq (Sigma.mk.inj hr1).2
        subst hS_eq
        have he_eq : e₁ = e₂ := by
          dsimp only [isInt] at hi₁ hi₂
          rw [dif_pos he1] at hi₁
          rw [dif_pos he2] at hi₂
          have hdel1 := hrz1 hi₁
          have hdel2 := hrz2 hi₂
          unfold depth at hdep2
          rw [← hσ_eq] at hdel2 hbp2 hdep2
          rw [← hz_eq] at hdel2
          set σ' := Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
            (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1)
          set z := σ₁ (getDesig σ₁ S₁ he1).1.2 i₁
          set B' := baseGraph G σ' S₁
          set v₁ := (getDesig σ₁ S₁ he1).1.2
          set u₁ := (getDesig σ₁ S₁ he1).1.1
          set v₂ := (getDesig σ₂ S₁ he2).1.2
          set u₂ := (getDesig σ₂ S₁ he2).1.1
          have hm_eq : leader (relDeg G σ' S₁) B' v₁ = leader (relDeg G σ' S₁) B' v₂ := by
            have hz_v1 : leader (relDeg G σ' S₁) B' z = leader (relDeg G σ' S₁) B' v₁ :=
              Lemma16Helpers.leader_congr_16 _ B' hi₁.symm
            have hz_v2 : leader (relDeg G σ' S₁) B' z = leader (relDeg G σ' S₁) B' v₂ :=
              Lemma16Helpers.leader_congr_16 _ B'
                ((hdel2.mono (fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1)).symm)
            exact hz_v1.symm.trans hz_v2
          set m := leader (relDeg G σ' S₁) B' v₁
          rw [← hm_eq] at hbp2
          have hz_m : B'.Reachable z m :=
            hi₁.symm.trans (Lemma16Helpers.reachable_leader_16 _ B' v₁)
          obtain ⟨q, hq⟩ := hz_m.exists_walk_length_eq_dist
          have hidx1 := Lemma16Helpers.bridge_edge_idxOf_shortest B' e₁ v₁ u₁ m
            ((getDesig σ₁ S₁ he1).2.1.trans Sym2.eq_swap) hbp1.2 hbp1.1 q rfl hq hdel1
          have hidx2 := Lemma16Helpers.bridge_edge_idxOf_shortest B' e₂ v₂ u₂ m
            ((getDesig σ₂ S₁ he2).2.1.trans Sym2.eq_swap) hbp2.2 hbp2.1 q rfl hq hdel2
          have hdist1 : B'.dist v₁ m = j + 1 := hdep1
          have hdist2 : B'.dist v₂ m = j + 1 := by
            rwa [← hm_eq] at hdep2
          have hidx_eq : q.edges.idxOf e₁ = q.edges.idxOf e₂ := by
            rw [hidx1.2.2, hidx2.2.2, hdist1, hdist2]
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hidx1.1)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hidx2.1)
          rw [← h1, ← h2]
          simp only [hidx_eq]
        apply hsw_inj _ hx₁' _ hx₂'
        dsimp only [sw]; simp only [dif_pos he1, dif_pos he2]
        exact Sigma.ext hσ_eq (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext he_eq (heq_of_eq hz_eq)))))
      have hwt_le : ∀ x ∈ SrcInt, wt x ≤ cInt * wS (fInt x).1 (fInt x).2.1 := by
        intro x hx
        have hx' := (Finset.mem_filter.1 hx).1
        obtain ⟨σ, S, e, i, he, rfl, _, _, _, _, _, _, hwS, hwU, _, _⟩ := hsw_prop x hx'
        have hQ : Q S (getDesig σ S he).1.1 (getDesig σ S he).1.2 := by
          dsimp only [Src] at hx'
          have h1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_sigma.1 (Finset.mem_sigma.1 hx').2).2).1).2
          rw [dif_pos he] at h1; exact h1.2
        dsimp only [fInt, sw]; rw [dif_pos he]
        by_cases hvS : (getDesig σ S he).1.2 ∈ S
        · exact le_trans (hwS hvS).2 (mul_le_mul_of_nonneg_right (hcS S _ _ hQ hvS).2 (hwS_nn _ S))
        · exact le_trans (hwU hvS) (mul_le_mul_of_nonneg_right hcU.2 (hwS_nn _ S))
      calc ∑ x ∈ SrcInt, wt x
          ≤ ∑ x ∈ SrcInt, cInt * wS (fInt x).1 (fInt x).2.1 := Finset.sum_le_sum hwt_le
        _ ≤ ∑ y ∈ IntTgt, cInt * wS y.1 y.2.1 := by
            apply Lemma16Helpers.sum_le_sum_of_injOn_16 SrcInt IntTgt fInt
              (fun y => cInt * wS y.1 y.2.1) hfInt_mem (fun x₁ hx₁ x₂ hx₂ => hfInt_inj x₁ hx₁ x₂ hx₂)
            intro y _
            exact mul_nonneg (le_trans (by norm_num) hcU.2) (hwS_nn y.1 y.2.1)
        _ = cInt * (Fintype.card V : ℝ) * ((outcomes G 2).card : ℝ) := by
            dsimp only [IntTgt]
            rw [Finset.sum_sigma]
            simp_rw [Finset.sum_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : ∑ σ' ∈ outcomes G 2, ∑ _S : Finset V, (Fintype.card V : ℝ) * (cInt * wS σ' _S) =
                cInt * (Fintype.card V : ℝ) * ∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro σ' _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro S _
              ring
            rw [this]
            have hsum1 : ∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S = ((outcomes G 2).card : ℝ) := by
              calc ∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S
                  = ∑ σ' ∈ outcomes G 2, (1 : ℝ) := Finset.sum_congr rfl (fun σ' hσ' => hsum_wS σ' hσ')
                _ = ((outcomes G 2).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hsum1]
    have hRes_le : ∑ x ∈ SrcRes, wt x ≤
        cS * (∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S * (markedDepth G σ' S (j + 1) : ℝ)) +
        cU * (∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S * (unmarkedDepth G σ' S (j + 1) : ℝ)) := by
      let ResTgt := (outcomes G 2).sigma fun σ' =>
        (Finset.univ : Finset (Finset V)).sigma fun S =>
          (crossingEdges G (baseGraph G σ' S)).filter fun e' =>
            ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G σ' S) (baseGraph G σ' S) z v ∧
              depth (relDeg G σ' S) (baseGraph G σ' S) v = j + 1 ∧ Allowed S v z
      let fRes (x : (_ : V → Fin 2 → V) × (_ : Finset V) × (_ : Sym2 V) × Fin 2) :
          (_ : V → Fin 2 → V) × (_ : Finset V) × Sym2 V :=
        if he : x.2.2.1 ∈ crossingEdges G (baseGraph G x.1 x.2.1) then
          ⟨(sw x).1, x.2.1, s((getDesig x.1 x.2.1 he).1.2, (sw x).2.2.2)⟩
        else ⟨x.1, x.2.1, x.2.2.1⟩
      have hfRes_mem : ∀ x ∈ SrcRes, fRes x ∈ ResTgt := by
        intro x hx
        have hx' := (Finset.mem_filter.1 hx).1
        have hnot_i := (Finset.mem_filter.1 hx).2
        obtain ⟨σ, S, e, i, he, rfl, hσ', _, _, _, hdep, _, _, _, _, hres⟩ := hsw_prop x hx'
        dsimp only [isInt] at hnot_i; rw [dif_pos he] at hnot_i
        obtain ⟨hcross', hcl', hall'⟩ := hres hnot_i
        simp only [fRes, sw, dif_pos he]
        exact Finset.mem_sigma.2 ⟨hσ', Finset.mem_sigma.2 ⟨Finset.mem_univ _,
          Finset.mem_filter.2 ⟨hcross', _, _, rfl, hcl', hdep, hall'⟩⟩⟩
      have hfRes_inj : ∀ x₁ ∈ SrcRes, ∀ x₂ ∈ SrcRes, fRes x₁ = fRes x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hx₁' := (Finset.mem_filter.1 hx₁).1
        have hx₂' := (Finset.mem_filter.1 hx₂).1
        have hni₁ := (Finset.mem_filter.1 hx₁).2
        have hni₂ := (Finset.mem_filter.1 hx₂).2
        obtain ⟨σ₁, S₁, e₁, i₁, he1, rfl, _, _, _, hbp1, _, _, _, _, _, hres1⟩ := hsw_prop x₁ hx₁'
        obtain ⟨σ₂, S₂, e₂, i₂, he2, rfl, _, _, _, hbp2, _, _, _, _, _, hres2⟩ := hsw_prop x₂ hx₂'
        dsimp only [isInt] at hni₁ hni₂
        rw [dif_pos he1] at hni₁
        rw [dif_pos he2] at hni₂
        obtain ⟨_, hcl1, _⟩ := hres1 hni₁
        obtain ⟨_, hcl2, _⟩ := hres2 hni₂
        simp only [fRes, sw, dif_pos he1, dif_pos he2] at heq
        have hσ_eq := (Sigma.mk.inj heq).1
        have hr1 := eq_of_heq (Sigma.mk.inj heq).2
        have hS_eq : S₁ = S₂ := (Sigma.mk.inj hr1).1
        have he'_eq : s((getDesig σ₁ S₁ he1).1.2, σ₁ (getDesig σ₁ S₁ he1).1.2 i₁) =
            s((getDesig σ₂ S₂ he2).1.2, σ₂ (getDesig σ₂ S₂ he2).1.2 i₂) :=
          eq_of_heq (Sigma.mk.inj hr1).2
        subst hS_eq
        rw [← hσ_eq] at hcl2 hbp2
        have hvz_eq : (getDesig σ₁ S₁ he1).1.2 = (getDesig σ₂ S₁ he2).1.2 ∧
            σ₁ (getDesig σ₁ S₁ he1).1.2 i₁ = σ₂ (getDesig σ₂ S₁ he2).1.2 i₂ := by
          rcases Sym2.eq_iff.1 he'_eq with ⟨hv, hz⟩ | ⟨hvz, hzv⟩
          · exact ⟨hv, hz⟩
          · exfalso
            have hcl1' : CompLower (relDeg G (Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
                (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1)) S₁)
                (baseGraph G (Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
                (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1)) S₁)
                (getDesig σ₂ S₁ he2).1.2 (σ₂ (getDesig σ₂ S₁ he2).1.2 i₂) := by
              rw [← hvz, ← hzv]; exact hcl1
            exact lt_asymm hcl1' hcl2
        rcases hvz_eq with ⟨hv_eq, hz_eq⟩
        have he_eq : e₁ = e₂ := by
          set σ' := Function.update σ₁ (getDesig σ₁ S₁ he1).1.2
            (Function.update (σ₁ (getDesig σ₁ S₁ he1).1.2) i₁ (getDesig σ₁ S₁ he1).1.1)
          set B' := baseGraph G σ' S₁
          set v₁ := (getDesig σ₁ S₁ he1).1.2
          set u₁ := (getDesig σ₁ S₁ he1).1.1
          set u₂ := (getDesig σ₂ S₁ he2).1.1
          rw [← hv_eq] at hbp2
          set m := leader (relDeg G σ' S₁) B' v₁
          have hv_m : B'.Reachable v₁ m := Lemma16Helpers.reachable_leader_16 _ B' v₁
          obtain ⟨q, hq⟩ := hv_m.exists_walk_length_eq_dist
          have hidx1 := Lemma16Helpers.bridge_edge_idxOf_shortest B' e₁ v₁ u₁ m
            ((getDesig σ₁ S₁ he1).2.1.trans Sym2.eq_swap) hbp1.2 hbp1.1 q rfl hq (SimpleGraph.Reachable.refl v₁)
          have hidx2 := Lemma16Helpers.bridge_edge_idxOf_shortest B' e₂ v₁ u₂ m
            ((getDesig σ₂ S₁ he2).2.1.trans Sym2.eq_swap |> fun h => by rwa [← hv_eq] at h)
            hbp2.2 hbp2.1 q rfl hq (SimpleGraph.Reachable.refl v₁)
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hidx1.1)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hidx2.1)
          rw [← h1, ← h2]; congr 1
          rw [hidx1.2.2, hidx2.2.2]
        apply hsw_inj _ hx₁' _ hx₂'
        dsimp only [sw]; simp only [dif_pos he1, dif_pos he2]
        exact Sigma.ext hσ_eq (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext he_eq (heq_of_eq hz_eq)))))
      have hwt_res : ∀ x ∈ SrcRes, wt x ≤
          (if (fRes x).2.2 ∈ (crossingEdges G (baseGraph G (fRes x).1 (fRes x).2.1)).filter (fun e' =>
              ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G (fRes x).1 (fRes x).2.1) (baseGraph G (fRes x).1 (fRes x).2.1) z v ∧
                depth (relDeg G (fRes x).1 (fRes x).2.1) (baseGraph G (fRes x).1 (fRes x).2.1) v = j + 1 ∧
                Allowed (fRes x).2.1 v z ∧ v ∈ (fRes x).2.1)
           then cS * wS (fRes x).1 (fRes x).2.1
           else cU * wS (fRes x).1 (fRes x).2.1) := by
        intro x hx
        have hx' := (Finset.mem_filter.1 hx).1
        have hnot_i := (Finset.mem_filter.1 hx).2
        obtain ⟨σ, S, e, i, he, rfl, _, _, _, _, hdep, _, hwS, hwU, _, hres⟩ := hsw_prop x hx'
        dsimp only [isInt] at hnot_i; rw [dif_pos he] at hnot_i
        obtain ⟨hcross', hcl', hall'⟩ := hres hnot_i
        have hQ : Q S (getDesig σ S he).1.1 (getDesig σ S he).1.2 := by
          dsimp only [Src] at hx'
          have h1 := (Finset.mem_filter.1 (Finset.mem_sigma.1 (Finset.mem_sigma.1 (Finset.mem_sigma.1 hx').2).2).1).2
          rw [dif_pos he] at h1; exact h1.2
        simp only [fRes, sw, dif_pos he]
        split_ifs with hmem
        · have hvS : (getDesig σ S he).1.2 ∈ S := by
            rcases (Finset.mem_filter.1 hmem).2 with ⟨v', z', he', hcl'', _, _, hvS'⟩
            rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hvS'
            · exact absurd hcl' (lt_asymm hcl'')
          have hc_ge := (hcS S _ _ hQ hvS).1
          exact le_trans (hwS hvS).2 (mul_le_mul_of_nonneg_right hc_ge (hwS_nn _ S))
        · have hv_notS : (getDesig σ S he).1.2 ∉ S := by
            intro hvS; apply hmem
            exact Finset.mem_filter.2 ⟨hcross', _, _, rfl, hcl', hdep, hall', hvS⟩
          exact le_trans (hwU hv_notS) (mul_le_mul_of_nonneg_right hcU.1 (hwS_nn _ S))
      have hResTgt_split :
          ∑ y ∈ ResTgt, (if y.2.2 ∈ (crossingEdges G (baseGraph G y.1 y.2.1)).filter (fun e' =>
              ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G y.1 y.2.1) (baseGraph G y.1 y.2.1) z v ∧
                depth (relDeg G y.1 y.2.1) (baseGraph G y.1 y.2.1) v = j + 1 ∧
                Allowed y.2.1 v z ∧ v ∈ y.2.1)
           then cS * wS y.1 y.2.1 else cU * wS y.1 y.2.1) =
          cS * (∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S * (markedDepth G σ' S (j + 1) : ℝ)) +
          cU * (∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S * (unmarkedDepth G σ' S (j + 1) : ℝ)) := by
        dsimp only [ResTgt]
        rw [Finset.sum_sigma, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro σ' _
        rw [Finset.sum_sigma, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro S _
        dsimp only
        rw [Finset.sum_ite]
        congr 1
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_eq : (Finset.filter (fun e' => e' ∈ (crossingEdges G (baseGraph G σ' S)).filter (fun e' =>
              ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G σ' S) (baseGraph G σ' S) z v ∧
                depth (relDeg G σ' S) (baseGraph G σ' S) v = j + 1 ∧ Allowed S v z ∧ v ∈ S))
              ((crossingEdges G (baseGraph G σ' S)).filter fun e' =>
                ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G σ' S) (baseGraph G σ' S) z v ∧
                  depth (relDeg G σ' S) (baseGraph G σ' S) v = j + 1 ∧ Allowed S v z)).card =
              markedDepth G σ' S (j + 1) := by
            unfold markedDepth ownedCount
            congr 1; ext e'; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨_, he, v, z, heq, hcl, hdep, hall, hvS⟩
              exact ⟨he, v, z, heq, hcl, hdep, hall, hvS⟩
            · rintro ⟨he, v, z, heq, hcl, hdep, hall, hvS⟩
              exact ⟨⟨he, v, z, heq, hcl, hdep, hall⟩, he, v, z, heq, hcl, hdep, hall, hvS⟩
          dsimp only [wS]
          rw [hcard_eq]
          ring
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_eq : (Finset.filter (fun e' => e' ∉ (crossingEdges G (baseGraph G σ' S)).filter (fun e' =>
              ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G σ' S) (baseGraph G σ' S) z v ∧
                depth (relDeg G σ' S) (baseGraph G σ' S) v = j + 1 ∧ Allowed S v z ∧ v ∈ S))
              ((crossingEdges G (baseGraph G σ' S)).filter fun e' =>
                ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G σ' S) (baseGraph G σ' S) z v ∧
                  depth (relDeg G σ' S) (baseGraph G σ' S) v = j + 1 ∧ Allowed S v z)).card =
              unmarkedDepth G σ' S (j + 1) := by
            unfold unmarkedDepth ownedCount
            congr 1; ext e'; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨he, v, z, heq, hcl, hdep, hall⟩, hnot⟩
              refine ⟨he, v, z, heq, hcl, hdep, hall, ?_⟩
              intro hvS; apply hnot
              exact ⟨he, v, z, heq, hcl, hdep, hall, hvS⟩
            · rintro ⟨he, v, z, heq, hcl, hdep, hall, hv_notS⟩
              refine ⟨⟨he, v, z, heq, hcl, hdep, hall⟩, ?_⟩
              rintro ⟨_, v', z', heq', hcl', _, _, hvS'⟩
              rcases Sym2.eq_iff.1 (heq.symm.trans heq') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hv_notS hvS'
              · exact lt_asymm hcl hcl'
          dsimp only [wS]
          rw [hcard_eq]
          ring
      calc ∑ x ∈ SrcRes, wt x
          ≤ ∑ x ∈ SrcRes, (if (fRes x).2.2 ∈ (crossingEdges G (baseGraph G (fRes x).1 (fRes x).2.1)).filter (fun e' =>
              ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G (fRes x).1 (fRes x).2.1) (baseGraph G (fRes x).1 (fRes x).2.1) z v ∧
                depth (relDeg G (fRes x).1 (fRes x).2.1) (baseGraph G (fRes x).1 (fRes x).2.1) v = j + 1 ∧
                Allowed (fRes x).2.1 v z ∧ v ∈ (fRes x).2.1)
             then cS * wS (fRes x).1 (fRes x).2.1 else cU * wS (fRes x).1 (fRes x).2.1) :=
            Finset.sum_le_sum hwt_res
        _ ≤ ∑ y ∈ ResTgt, (if y.2.2 ∈ (crossingEdges G (baseGraph G y.1 y.2.1)).filter (fun e' =>
              ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G y.1 y.2.1) (baseGraph G y.1 y.2.1) z v ∧
                depth (relDeg G y.1 y.2.1) (baseGraph G y.1 y.2.1) v = j + 1 ∧
                Allowed y.2.1 v z ∧ v ∈ y.2.1)
             then cS * wS y.1 y.2.1 else cU * wS y.1 y.2.1) := by
            apply Lemma16Helpers.sum_le_sum_of_injOn_16 SrcRes ResTgt fRes
              (fun y => if y.2.2 ∈ (crossingEdges G (baseGraph G y.1 y.2.1)).filter (fun e' =>
                  ∃ v z, e' = s(v, z) ∧ CompLower (relDeg G y.1 y.2.1) (baseGraph G y.1 y.2.1) z v ∧
                    depth (relDeg G y.1 y.2.1) (baseGraph G y.1 y.2.1) v = j + 1 ∧
                    Allowed y.2.1 v z ∧ v ∈ y.2.1)
                then cS * wS y.1 y.2.1 else cU * wS y.1 y.2.1)
              hfRes_mem (fun x₁ hx₁ x₂ hx₂ => hfRes_inj x₁ hx₁ x₂ hx₂)
            intro y _
            split_ifs
            · exact mul_nonneg hcS_nn (hwS_nn y.1 y.2.1)
            · exact mul_nonneg (le_trans (by norm_num) hcU.1) (hwS_nn y.1 y.2.1)
        _ = cS * (∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S * (markedDepth G σ' S (j + 1) : ℝ)) +
            cU * (∑ σ' ∈ outcomes G 2, ∑ S : Finset V, wS σ' S * (unmarkedDepth G σ' S (j + 1) : ℝ)) :=
            hResTgt_split
    linarith [hSrc_eq, hsplit_src, hInt_le, hRes_le]

open TwoChoicesSuffice.KOut in
set_option maxHeartbeats 400000 in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) (j : ℕ) :
    markedExpect G (fun σ S => (totalDepth G σ S j : ℝ)) ≤
        (8 / 7 : ℝ) * (Fintype.card V : ℝ) +
          (8 / 7 : ℝ) * markedExpect G (fun σ S => (markedDepth G σ S (j + 1) : ℝ)) +
          (4 / 7 : ℝ) * markedExpect G (fun σ S => (unmarkedDepth G σ S (j + 1) : ℝ)) ∧
      markedExpect G (fun σ S => (markedDepth G σ S j : ℝ)) ≤
        (4 / 7 : ℝ) * (Fintype.card V : ℝ) +
          (4 / 7 : ℝ) * markedExpect G (fun σ S => (unmarkedDepth G σ S (j + 1) : ℝ)) := by
  have hne_out : (outcomes G 2).Nonempty := outcomes_nonempty G 2
  have hcard_pos : (0 : ℝ) < ((outcomes G 2).card : ℝ) :=
    Nat.cast_pos.2 (Finset.Nonempty.card_pos hne_out)
  constructor
  · have h1 := main_bound_16 G j (fun S u v => Allowed S u v) (fun _ _ _ h => h) (8 / 7) (4 / 7) (8 / 7)
      (by norm_num) (fun _ _ _ _ _ => ⟨by norm_num, by norm_num⟩) ⟨le_rfl, by norm_num⟩
    have htot_nat : ∀ σ S, totalDepth G σ S j =
        ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Allowed S u v) := by
      intro σ S
      unfold totalDepth markedDepth unmarkedDepth ownedCount
      have hdisj : Disjoint
          ((crossingEdges G (baseGraph G σ S)).filter fun e =>
            ∃ u v, e = s(u, v) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v u ∧
              depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ (fun u v => Allowed S u v ∧ u ∈ S) u v)
          ((crossingEdges G (baseGraph G σ S)).filter fun e =>
            ∃ u v, e = s(u, v) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v u ∧
              depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ (fun u v => Allowed S u v ∧ u ∉ S) u v) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rcases (Finset.mem_filter.1 h1).2 with ⟨u₁, v₁, he1, hcl1, _, _, hu1⟩
        rcases (Finset.mem_filter.1 h2).2 with ⟨u₂, v₂, he2, hcl2, _, _, hu2⟩
        rcases Sym2.eq_iff.1 (he1.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu2 hu1
        · exact lt_asymm hcl1 hcl2
      trans (
        ((crossingEdges G (baseGraph G σ S)).filter fun e =>
          ∃ u v, e = s(u, v) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v u ∧
            depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ (fun u v => Allowed S u v ∧ u ∈ S) u v) ∪
        ((crossingEdges G (baseGraph G σ S)).filter fun e =>
          ∃ u v, e = s(u, v) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v u ∧
            depth (relDeg G σ S) (baseGraph G σ S) u = j ∧ (fun u v => Allowed S u v ∧ u ∉ S) u v)).card
      · convert (Finset.card_union_of_disjoint hdisj).symm
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨he, u, v, h1, h2, h3, h4, _⟩ | ⟨he, u, v, h1, h2, h3, h4, _⟩) <;>
            exact ⟨he, u, v, h1, h2, h3, h4⟩
        · rintro ⟨he, u, v, h1, h2, h3, h4⟩
          by_cases hu : u ∈ S
          · left; exact ⟨he, u, v, h1, h2, h3, h4, hu⟩
          · right; exact ⟨he, u, v, h1, h2, h3, h4, hu⟩
    have htot : ∀ σ S, (totalDepth G σ S j : ℝ) =
        (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Allowed S u v) : ℝ) :=
      fun σ S => congr_arg Nat.cast (htot_nat σ S)
    rw [expect_eq_sum_16, expect_eq_sum_16, expect_eq_sum_16]
    simp_rw [htot]
    rw [div_le_iff₀ hcard_pos]
    calc ∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S *
            (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Allowed S u v) : ℝ)
        ≤ (8 / 7 : ℝ) * (Fintype.card V : ℝ) * ((outcomes G 2).card : ℝ) +
            (8 / 7 : ℝ) * (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (markedDepth G σ S (j + 1) : ℝ)) +
            (4 / 7 : ℝ) * (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (unmarkedDepth G σ S (j + 1) : ℝ)) := h1
      _ = ((8 / 7 : ℝ) * (Fintype.card V : ℝ) +
            (8 / 7 : ℝ) * ((∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (markedDepth G σ S (j + 1) : ℝ)) /
              ((outcomes G 2).card : ℝ)) +
            (4 / 7 : ℝ) * ((∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (unmarkedDepth G σ S (j + 1) : ℝ)) /
              ((outcomes G 2).card : ℝ))) * ((outcomes G 2).card : ℝ) := by
          simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hcard_pos.ne']
  · have h2 := main_bound_16 G j (fun S u v => Allowed S u v ∧ u ∈ S) (fun _ _ _ h => h.1) 0 (4 / 7) (4 / 7)
      le_rfl (fun S u v ⟨hAll, huS⟩ hvS => absurd ⟨huS, hvS⟩ hAll) ⟨le_rfl, le_rfl⟩
    have hmk : ∀ σ S, (markedDepth G σ S j : ℝ) =
        (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Allowed S u v ∧ u ∈ S) : ℝ) := by
      intro σ S; rfl
    rw [expect_eq_sum_16, expect_eq_sum_16]
    simp_rw [hmk]
    rw [div_le_iff₀ hcard_pos]
    calc ∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S *
            (ownedCount (relDeg G σ S) G (baseGraph G σ S) j (fun u v => Allowed S u v ∧ u ∈ S) : ℝ)
        ≤ (4 / 7 : ℝ) * (Fintype.card V : ℝ) * ((outcomes G 2).card : ℝ) +
            0 * (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (markedDepth G σ S (j + 1) : ℝ)) +
            (4 / 7 : ℝ) * (∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (unmarkedDepth G σ S (j + 1) : ℝ)) := h2
      _ = ((4 / 7 : ℝ) * (Fintype.card V : ℝ) +
            (4 / 7 : ℝ) * ((∑ σ ∈ outcomes G 2, ∑ S : Finset V, wS_16 G σ S * (unmarkedDepth G σ S (j + 1) : ℝ)) /
              ((outcomes G 2).card : ℝ))) * ((outcomes G 2).card : ℝ) := by
          simp only [zero_mul, add_zero, add_mul, mul_assoc, div_mul_cancel₀ _ hcard_pos.ne']
