-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.sample_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:23:26.217249+00:00
-- url     : https://prove2.me/submissions/8deff40b-305f-44f5-92c9-d16b82ba9689

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS
open LabeledHypergraph
namespace L41

variable {n : ℕ} {E : Type}

lemma rep_fix {x : MarkedState n} {a : Fin n} (ha : a ∈ MarkedState.reps x) : x.1 a = a := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
  exact x.2 v

/-- A representative that lies among the endpoints of `e` but is not the head of the copy `c`
is deleted by the contraction. -/
lemma not_mem_reps_contract (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) (c : Bool)
    {a : Fin n} (ha : a ∈ H.endpoints x e)
    (hne : ∀ h : (H.endpoints x e).Nonempty, headOf (H.endpoints x e) h c ≠ a) :
    a ∉ MarkedState.reps (H.contract x e c) := by
  intro hmem
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
  simp only [contract] at hv
  split_ifs at hv with h1
  · exact hne _ hv
  · exact h1 (hv ▸ ha)

lemma crosses_mem_endpoints (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) {a : Fin n}
    (hcr : H.Crosses e (MarkedState.block x a)) :
    a ∈ H.endpoints x e ∧ ∃ u ∈ H.endpoints x e, u ≠ a := by
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := hcr
  rw [Finset.mem_inter] at hv
  rw [Finset.mem_sdiff] at hu
  have hva : x.1 v = a := by simpa [MarkedState.block] using hv.2
  have hua : x.1 u ≠ a := by simpa [MarkedState.block] using hu.2
  refine ⟨Finset.mem_image.mpr ⟨v, hv.1, hva⟩, x.1 u, Finset.mem_image.mpr ⟨u, hu.1, rfl⟩, hua⟩

lemma nonloop_of_crosses (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) {a : Fin n}
    (hcr : H.Crosses e (MarkedState.block x a)) : H.IsNonloop x e := by
  obtain ⟨ha, u, hu, hua⟩ := crosses_mem_endpoints H x e hcr
  unfold IsNonloop
  have : ({a, u} : Finset (Fin n)) ⊆ H.endpoints x e := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.mp hz]; exact hu
  have h2 : ({a, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hua)
  exact h2 ▸ Finset.card_le_card this

lemma headOf_false_ne_true (ep : Finset (Fin n)) (h : ep.Nonempty) (h2 : 2 ≤ ep.card) :
    headOf ep h false ≠ headOf ep h true := by
  simp only [headOf, Bool.false_eq_true, ↓reduceIte]
  intro heq
  have hlt : ep.min' h < ep.max' h := Finset.min'_lt_max'_of_card ep (by omega)
  exact (ne_of_lt hlt) heq

/-- The count of killing copies of `e` dominates the number of protected blocks that `e` crosses. -/
lemma kill_count_ge (H : LabeledHypergraph n E) (x : MarkedState n) (w : VertexPair n)
    (a b : Fin n) (hw : w.1 = {a, b}) (hab : a ≠ b) (e : E) :
    ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℕ) ≤
      ((if H.IsKilling w x e false then 1 else 0) + (if H.IsKilling w x e true then 1 else 0) : ℕ) := by
  have killing_of : ∀ (c : Bool) (z : Fin n), z ∈ w.1 → H.IsNonloop x e →
      z ∈ H.endpoints x e → (∀ h, headOf (H.endpoints x e) h c ≠ z) → H.IsKilling w x e c := by
    intro c z hz hnl hze hne
    refine ⟨hnl, fun hsub => ?_⟩
    exact not_mem_reps_contract H x e c hze hne (hsub hz)
  have ha_w : a ∈ w.1 := by rw [hw]; simp
  have hb_w : b ∈ w.1 := by rw [hw]; simp
  by_cases hA : H.Crosses e (MarkedState.block x a)
  · have hnl := nonloop_of_crosses H x e hA
    obtain ⟨haE, -⟩ := crosses_mem_endpoints H x e hA
    have hne : (H.endpoints x e).Nonempty := ⟨a, haE⟩
    have hdist := headOf_false_ne_true (H.endpoints x e) hne hnl
    by_cases hB : H.Crosses e (MarkedState.block x b)
    · obtain ⟨hbE, -⟩ := crosses_mem_endpoints H x e hB
      -- every copy kills one of `a`, `b`
      have hk : ∀ c, H.IsKilling w x e c := by
        intro c
        by_cases hca : headOf (H.endpoints x e) hne c = a
        · apply killing_of c b hb_w hnl hbE
          intro h' heq
          exact hab (hca.symm.trans heq)
        · apply killing_of c a ha_w hnl haE
          intro h' heq
          exact hca heq
      simp [hA, hB, hk]
    · -- `a` is the head of at most one copy
      by_cases hfa : headOf (H.endpoints x e) hne false = a
      · have hk : H.IsKilling w x e true := by
          apply killing_of true a ha_w hnl haE
          intro h' heq
          exact hdist (hfa.trans heq.symm)
        simp [hA, hB, hk]
      · have hk : H.IsKilling w x e false := by
          apply killing_of false a ha_w hnl haE
          intro h' heq
          exact hfa heq
        simp [hA, hB, hk]
  · by_cases hB : H.Crosses e (MarkedState.block x b)
    · have hnl := nonloop_of_crosses H x e hB
      obtain ⟨hbE, -⟩ := crosses_mem_endpoints H x e hB
      have hne : (H.endpoints x e).Nonempty := ⟨b, hbE⟩
      have hdist := headOf_false_ne_true (H.endpoints x e) hne hnl
      by_cases hfb : headOf (H.endpoints x e) hne false = b
      · have hk : H.IsKilling w x e true := by
          apply killing_of true b hb_w hnl hbE
          intro h' heq
          exact hdist (hfb.trans heq.symm)
        simp [hA, hB, hk]
      · have hk : H.IsKilling w x e false := by
          apply killing_of false b hb_w hnl hbE
          intro h' heq
          exact hfb heq
        simp [hA, hB, hk]
    · simp [hA, hB]

lemma block_nontrivial (x : MarkedState n) (a b : Fin n) (hab : a ≠ b)
    (ha : a ∈ MarkedState.reps x) (hb : b ∈ MarkedState.reps x) :
    MarkedState.block x a ∈ nontrivialCuts n := by
  simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and, IsNontrivialCut]
  refine ⟨⟨a, by simp [MarkedState.block, rep_fix ha]⟩, fun h => ?_⟩
  have : b ∈ MarkedState.block x a := h ▸ Finset.mem_univ b
  simp [MarkedState.block, rep_fix hb] at this
  exact hab this.symm

lemma minCut_le_cut [Fintype E] (H : LabeledHypergraph n E) (r : E → ℝ) (S : Finset (Fin n))
    (hS : S ∈ nontrivialCuts n) : H.minCut r ≤ H.cutWeight r S := by
  unfold minCut
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS

end L41
end HypergraphUnreliability.FPRAS

namespace HypergraphUnreliability.FPRAS.A2

open LabeledHypergraph

variable {E : Type} [Fintype E]

lemma failureMass_nonneg (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (D : Finset E) :
    0 ≤ failureMass p D := by
  unfold failureMass
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun e _ => (hp e).1)
  · exact Finset.prod_nonneg (fun e _ => by linarith [(hp e).2])

lemma prodProb_nonneg (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A : Finset E → Prop) :
    0 ≤ prodProb p A := by
  unfold prodProb
  exact Finset.sum_nonneg (fun D _ => by split_ifs; exact failureMass_nonneg p hp D; exact le_rfl)

lemma sum_failureMass (p : E → ℝ) : ∑ D : Finset E, failureMass p D = 1 := by
  have h := Finset.prod_add p (fun e => 1 - p e) (Finset.univ : Finset E)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [Finset.powerset_univ] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro D _
  unfold failureMass
  rw [Finset.compl_eq_univ_sdiff]

lemma prodProb_le_one (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A : Finset E → Prop) :
    prodProb p A ≤ 1 := by
  rw [← sum_failureMass p]
  unfold prodProb
  exact Finset.sum_le_sum (fun D _ => by split_ifs; exact le_rfl; exact failureMass_nonneg p hp D)

/-- Probability that every label of `C` fails. -/
lemma prodProb_superset (p : E → ℝ) (C : Finset E) :
    prodProb p (fun D => C ⊆ D) = ∏ e ∈ C, p e := by
  have h := Finset.prod_add p (fun e => if e ∈ C then 0 else 1 - p e) (Finset.univ : Finset E)
  rw [Finset.powerset_univ] at h
  have hl : ∏ i, (p i + if i ∈ C then 0 else 1 - p i) = ∏ e ∈ C, p e := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ C)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ C), (p i + if i ∈ C then 0 else 1 - p i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [if_neg hi.2]; ring
    rw [h2, mul_one]
    apply Finset.prod_congr rfl
    intro i hi; rw [if_pos hi]; ring
  rw [← hl, h]
  unfold prodProb failureMass
  apply Finset.sum_congr rfl
  intro D _
  by_cases hCD : C ⊆ D
  · rw [if_pos hCD, Finset.compl_eq_univ_sdiff]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have : i ∉ C := fun h => (Finset.mem_sdiff.mp hi).2 (hCD h)
    rw [if_neg this]
  · rw [if_neg hCD]
    obtain ⟨i, hiC, hiD⟩ := Finset.not_subset.mp hCD
    symm
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (i := i)
    · simp [hiD]
    · rw [if_pos hiC]

lemma prodProb_mono_event (p : E → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (A B : Finset E → Prop)
    (hAB : ∀ D, A D → B D) : prodProb p A ≤ prodProb p B := by
  unfold prodProb
  apply Finset.sum_le_sum
  intro D _
  by_cases hA : A D
  · rw [if_pos hA, if_pos (hAB D hA)]
  · rw [if_neg hA]; split_ifs; exact failureMass_nonneg p hp D; exact le_rfl

/-- Changing one coordinate downwards decreases the probability of an increasing event. -/
lemma prodProb_mono_single (A : Finset E → Prop) (hA : IsIncreasing A) (p q : E → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) (a : E)
    (hagree : ∀ e, e ≠ a → q e = p e) (hqa : q a ≤ p a) : prodProb q A ≤ prodProb p A := by
  have key : ∀ r : E → ℝ, prodProb r A = ∑ t ∈ (Finset.univ.erase a).powerset,
      ((if A t then (1 - r a) else 0) + (if A (insert a t) then r a else 0)) *
        ((∏ e ∈ t, r e) * ∏ e ∈ tᶜ.erase a, (1 - r e)) := by
    intro r
    unfold prodProb
    rw [show (Finset.univ : Finset (Finset E)) = (insert a (Finset.univ.erase a)).powerset by
      rw [Finset.insert_erase (Finset.mem_univ a), Finset.powerset_univ]]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase a _), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hat : a ∉ t := fun h => Finset.notMem_erase a _ (ht h)
    have hc1 : ∏ e ∈ tᶜ, (1 - r e) = (1 - r a) * ∏ e ∈ tᶜ.erase a, (1 - r e) := by
      rw [Finset.mul_prod_erase tᶜ (fun e => 1 - r e) (by simpa using hat)]
    have hc2 : (insert a t)ᶜ = tᶜ.erase a := by
      ext e; simp [Finset.mem_erase, and_comm]
    unfold failureMass
    rw [hc1, hc2, Finset.prod_insert hat]
    split_ifs <;> ring
  rw [key q, key p]
  apply Finset.sum_le_sum
  intro t ht
  rw [Finset.mem_powerset] at ht
  have hat : a ∉ t := fun h => Finset.notMem_erase a _ (ht h)
  have hR : (∏ e ∈ t, q e) * ∏ e ∈ tᶜ.erase a, (1 - q e) =
      (∏ e ∈ t, p e) * ∏ e ∈ tᶜ.erase a, (1 - p e) := by
    congr 1
    · exact Finset.prod_congr rfl (fun e he => hagree e (fun h => hat (h ▸ he)))
    · exact Finset.prod_congr rfl (fun e he => by rw [hagree e (Finset.ne_of_mem_erase he)])
  rw [hR]
  have hRnn : 0 ≤ (∏ e ∈ t, p e) * ∏ e ∈ tᶜ.erase a, (1 - p e) :=
    mul_nonneg (Finset.prod_nonneg (fun e _ => (hp e).1))
      (Finset.prod_nonneg (fun e _ => by linarith [(hp e).2]))
  apply mul_le_mul_of_nonneg_right _ hRnn
  by_cases h1 : A t
  · have h2 : A (insert a t) := hA t _ (Finset.subset_insert a t) h1
    rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; linarith
  · rw [if_neg h1, if_neg h1]
    split_ifs
    · linarith
    · exact le_rfl

lemma prodProb_mono (A : Finset E → Prop) (hA : IsIncreasing A) (p q : E → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (hqp : ∀ e, q e ≤ p e) : prodProb q A ≤ prodProb p A := by
  let r : Finset E → E → ℝ := fun s e => if e ∈ s then q e else p e
  have hr : ∀ s e, r s e ∈ Set.Icc (0:ℝ) 1 := by
    intro s e; simp only [r]; split_ifs; exact hq e; exact hp e
  have hs : ∀ s : Finset E, prodProb (r s) A ≤ prodProb p A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [r]
    | insert a s has ih =>
      refine le_trans ?_ ih
      apply prodProb_mono_single A hA (r s) (r (insert a s)) (hr s) (hr _) a
      · intro e he; simp [r, he]
      · simp [r, has, hqp a]
  have := hs Finset.univ
  simpa [r] using this

lemma disconnected_increasing {n : ℕ} (H : LabeledHypergraph n E) : IsIncreasing H.Disconnected := by
  intro D D' hDD' ⟨S, hS, hcr⟩
  exact ⟨S, hS, fun e he => hcr e (fun h => he (hDD' h))⟩

lemma unreliability_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (H : LabeledHypergraph n E) (p : E → ℝ) :
    H.unreliability p = 0 := by
  unfold unreliability prodProb
  apply Finset.sum_eq_zero
  intro D _
  rw [if_neg]
  rintro ⟨S, ⟨⟨v, hv⟩, hne⟩, -⟩
  apply hne
  ext u
  simp only [Finset.mem_univ, iff_true]
  have : u = v := by
    have := u.2; have := v.2; ext; omega
  rw [this]; exact hv


section Comp

open HypergraphUnreliability.FPRAS.Discrete

variable (x : RawInstance)

lemma beta_ge (e : Fin x.edges.length) : Nat.size (denOf x e) + 2 ≤ β x := by
  unfold β
  exact Finset.single_le_sum (f := fun e => Nat.size (denOf x e) + 2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ e)

lemma L_ge_beta (hn : 1 ≤ x.n) : β x ≤ L x := by
  unfold L
  nlinarith

lemma keep_le (e : Fin x.edges.length) : keep x e ≤ 2 ^ Q x := Nat.findGreatest_le _

lemma keep_spec (hL : 0 < L x) (e : Fin x.edges.length) :
    keep x e ^ (2 * L x) * denOf x e ≤ numOf x e * 2 ^ (2 * L x * Q x) := by
  unfold keep
  refine Nat.findGreatest_spec (P := fun k => k ^ (2 * L x) * denOf x e ≤
    numOf x e * 2 ^ (2 * L x * Q x)) (m := 0) (Nat.zero_le _) ?_
  show 0 ^ (2 * L x) * denOf x e ≤ _
  rw [zero_pow (by omega)]; simp

lemma y_nonneg' (e : Fin x.edges.length) : 0 ≤ y x e := by unfold y; positivity

lemma y_le_one (e : Fin x.edges.length) : y x e ≤ 1 := by
  unfold y
  rw [div_le_one (by positivity)]
  exact_mod_cast keep_le x e

lemma compProb_mem (e : Fin x.edges.length) : compProb x e ∈ Set.Icc (0:ℝ) 1 := by
  unfold compProb
  have h0 : (0:ℝ) ≤ ((y x e : ℚ) : ℝ) := by exact_mod_cast y_nonneg' x e
  have h1 : ((y x e : ℚ) : ℝ) ≤ 1 := by exact_mod_cast y_le_one x e
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

lemma edge_mem (e : Fin x.edges.length) : x.edges.get e ∈ x.edges := List.get_mem _ _

lemma den_pos (hx : x.Valid) (e : Fin x.edges.length) : 0 < denOf x e :=
  hx.fail_den _ (edge_mem x e)

lemma num_le_den (hx : x.Valid) (e : Fin x.edges.length) : numOf x e ≤ denOf x e :=
  hx.fail_le _ (edge_mem x e)

lemma failProb_eq (e : Fin x.edges.length) :
    x.failProb e = (numOf x e : ℝ) / (denOf x e : ℝ) := by
  unfold RawInstance.failProb Frac.val numOf denOf
  push_cast; ring

lemma failProb_mem (hx : x.Valid) (e : Fin x.edges.length) : x.failProb e ∈ Set.Icc (0:ℝ) 1 := by
  rw [failProb_eq]
  have hd : (0:ℝ) < denOf x e := by exact_mod_cast den_pos x hx e
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hd]; exact_mod_cast num_le_den x hx e

lemma compProb_eq (e : Fin x.edges.length) :
    compProb x e = ((keep x e : ℝ) / (2:ℝ) ^ Q x) ^ (2 * L x) := by
  unfold compProb y; push_cast; ring

lemma compProb_le (hx : x.Valid) (hL : 0 < L x) (e : Fin x.edges.length) :
    compProb x e ≤ x.failProb e := by
  rw [compProb_eq, failProb_eq, div_pow, div_le_div_iff₀ (by positivity)
    (by exact_mod_cast den_pos x hx e)]
  have := keep_spec x hL e
  have h2 : ((2:ℝ) ^ Q x) ^ (2 * L x) = (2:ℝ) ^ (2 * L x * Q x) := by
    rw [← pow_mul, mul_comm (Q x)]
  rw [h2]
  exact_mod_cast this

lemma eps_cε (hx : x.Valid) : 1 ≤ ((x.ε.val : ℚ) : ℝ) * (cε x : ℝ) := by
  have hnum : 0 < x.ε.num := hx.ε_pos
  have hden : 0 < x.ε.den := hx.ε_den
  have hc : x.ε.den ≤ cε x * x.ε.num := by
    unfold cε
    have := Nat.div_add_mod (x.ε.den + x.ε.num - 1) x.ε.num
    have := Nat.mod_lt (x.ε.den + x.ε.num - 1) hnum
    have : x.ε.num * ((x.ε.den + x.ε.num - 1) / x.ε.num) = ((x.ε.den + x.ε.num - 1) / x.ε.num) * x.ε.num :=
      Nat.mul_comm _ _
    omega
  unfold Frac.val
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hden)]
  have : (x.ε.den : ℝ) ≤ (cε x : ℝ) * x.ε.num := by exact_mod_cast hc
  linarith

lemma exp_neg_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hpos : 0 < 1 + t := by linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos t)]
  have : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  calc (1:ℝ) ≤ (1 + t) * (1 - t / 2) := this
    _ ≤ (1 - t / 2) * Real.exp t := by
      rw [mul_comm]; apply mul_le_mul_of_nonneg_left h1; linarith

/-- The discretized failure probability loses at most a factor `e^{-ε/(8m)}`. -/
lemma compProb_ge (hx : x.Valid) (hn : 1 ≤ x.n) (e : Fin x.edges.length) :
    Real.exp (-(((x.ε.val : ℚ) : ℝ) / (8 * (m x : ℝ)))) * x.failProb e ≤ compProb x e := by
  set ε : ℝ := ((x.ε.val : ℚ) : ℝ) with hε
  have hm : 1 ≤ m x := by unfold m; exact Nat.one_le_iff_ne_zero.mpr (Fin.pos e).ne'
  have hmR : (1:ℝ) ≤ m x := by exact_mod_cast hm
  have hεpos : 0 < ε := by
    rw [hε]; unfold Frac.val
    have := hx.ε_pos; have := hx.ε_den
    push_cast; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε]; unfold Frac.val
    have := hx.ε_lt; have hd := hx.ε_den
    push_cast
    rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast this.le
  set t := ε / (8 * (m x : ℝ)) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; nlinarith
  have hexp1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hpm := failProb_mem x hx e
  have hqm := compProb_mem x e
  have hL : 0 < L x := by unfold L; nlinarith
  -- case analysis
  by_cases hnum : numOf x e = 0
  · have : x.failProb e = 0 := by rw [failProb_eq, hnum]; simp
    rw [this, mul_zero]; exact hqm.1
  by_cases hk : keep x e = 2 ^ Q x
  · have : compProb x e = 1 := by
      rw [compProb_eq, hk]; push_cast
      rw [div_self (by positivity), one_pow]
    rw [this]
    calc Real.exp (-t) * x.failProb e ≤ 1 * 1 :=
          mul_le_mul hexp1 hpm.2 hpm.1 zero_le_one
      _ = 1 := by ring
  have hklt : keep x e < 2 ^ Q x := lt_of_le_of_ne (keep_le x e) hk
  set k := keep x e with hkdef
  set M := 2 ^ Q x with hM
  set Λ := 2 * L x with hΛ
  have hΛpos : 0 < Λ := by omega
  have hmax : ¬ ((k + 1) ^ Λ * denOf x e ≤ numOf x e * 2 ^ (Λ * Q x)) := by
    have := Nat.findGreatest_is_greatest (P := fun k => k ^ (2 * L x) * denOf x e ≤
      numOf x e * 2 ^ (2 * L x * Q x)) (k := k + 1) (n := 2 ^ Q x) (by
        show keep x e < k + 1; omega) (by omega)
    exact this
  push Not at hmax
  -- 2(k+1) > M
  have hden_lt : denOf x e < 2 ^ Λ := by
    have h1 := Nat.lt_size_self (denOf x e)
    have h2 : Nat.size (denOf x e) ≤ Λ := by
      have := beta_ge x e; have := L_ge_beta x hn; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hMk : M < 2 * (k + 1) := by
    have hMΛ : M ^ Λ = 2 ^ (Λ * Q x) := by rw [hM, ← pow_mul, mul_comm]
    have h1 : M ^ Λ < (2 * (k + 1)) ^ Λ := by
      rw [hMΛ, mul_pow]
      have hn1 : 1 ≤ numOf x e := Nat.one_le_iff_ne_zero.mpr hnum
      calc 2 ^ (Λ * Q x) ≤ numOf x e * 2 ^ (Λ * Q x) := Nat.le_mul_of_pos_left _ hn1
        _ < (k + 1) ^ Λ * denOf x e := hmax
        _ < (k + 1) ^ Λ * 2 ^ Λ := Nat.mul_lt_mul_of_pos_left hden_lt (by positivity)
        _ = 2 ^ Λ * (k + 1) ^ Λ := Nat.mul_comm _ _
    exact (Nat.pow_lt_pow_iff_left hΛpos.ne').mp h1
  -- real versions
  have hMpos : (0:ℝ) < M := by rw [hM]; positivity
  have hkR : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hdenR : (0:ℝ) < denOf x e := by exact_mod_cast den_pos x hx e
  have hp_lt : x.failProb e < (((k:ℝ) + 1) / M) ^ Λ := by
    rw [failProb_eq, div_pow, div_lt_div_iff₀ hdenR (by positivity)]
    have h2 : ((M:ℕ):ℝ) ^ Λ = (2:ℝ) ^ (Λ * Q x) := by
      rw [hM]; push_cast; rw [← pow_mul, mul_comm (Q x)]
    have : ((numOf x e * 2 ^ (Λ * Q x) : ℕ) : ℝ) < (((k + 1) ^ Λ * denOf x e : ℕ) : ℝ) := by
      exact_mod_cast hmax
    push_cast at this h2 ⊢
    rw [h2]; linarith
  have hsplit : compProb x e = (((k:ℝ) + 1) / M) ^ Λ * ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by
    rw [compProb_eq, ← mul_pow]
    congr 1
    push_cast
    field_simp
    rw [← hkdef, hM]; push_cast; ring
  have hbern : 1 - (Λ:ℝ) / ((k:ℝ) + 1) ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by
    have := one_add_mul_le_pow (a := -(1 / ((k:ℝ) + 1))) (by
      have : 1 / ((k:ℝ) + 1) ≤ 1 := by rw [div_le_one hkR]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      linarith) Λ
    have e1 : (1:ℝ) + -(1 / ((k:ℝ) + 1)) = (k:ℝ) / ((k:ℝ) + 1) := by field_simp; ring
    rw [e1] at this
    have e2 : (1:ℝ) + (Λ:ℝ) * -(1 / ((k:ℝ) + 1)) = 1 - (Λ:ℝ) / ((k:ℝ) + 1) := by ring
    rw [e2] at this; exact this
  have hstep2 : 1 - 2 * (Λ:ℝ) / M ≤ 1 - (Λ:ℝ) / ((k:ℝ) + 1) := by
    have hMk' : (M:ℝ) < 2 * ((k:ℝ) + 1) := by exact_mod_cast hMk
    have : (Λ:ℝ) / ((k:ℝ) + 1) ≤ 2 * (Λ:ℝ) / M := by
      rw [div_le_div_iff₀ hkR hMpos]
      have : (0:ℝ) ≤ Λ := by positivity
      nlinarith
    linarith
  have hstep3 : Real.exp (-t) ≤ 1 - 2 * (Λ:ℝ) / M := by
    refine le_trans (exp_neg_le t ht0 ht1) ?_
    -- 2Λ/M ≤ t/2, i.e. 64 L m ≤ ε M
    have hQ : 64 * L x * m x * cε x < M := by rw [hM]; unfold Q; exact Nat.lt_size_self _
    have hQR : (64:ℝ) * L x * m x * cε x < M := by exact_mod_cast hQ
    have hec := eps_cε x hx
    have hLR : (0:ℝ) < L x := by exact_mod_cast hL
    have key : (64:ℝ) * L x * m x ≤ ε * M := by
      have h1 : (64:ℝ) * L x * m x * 1 ≤ (64:ℝ) * L x * m x * (ε * cε x) :=
        mul_le_mul_of_nonneg_left hec (by positivity)
      have h2 : ε * ((64:ℝ) * L x * m x * cε x) ≤ ε * M := mul_le_mul_of_nonneg_left hQR.le hεpos.le
      nlinarith
    have : 2 * (Λ:ℝ) / M ≤ t / 2 := by
      rw [ht, hΛ]; push_cast
      rw [div_le_iff₀ hMpos]
      rw [show ε / (8 * (m x : ℝ)) / 2 * M = ε * M / (16 * (m x : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hsplit]
  have hfac0 : 0 ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by positivity
  calc Real.exp (-t) * x.failProb e ≤ (1 - (Λ:ℝ) / ((k:ℝ) + 1)) * x.failProb e := by
        apply mul_le_mul_of_nonneg_right _ hpm.1; linarith
    _ ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ * x.failProb e := mul_le_mul_of_nonneg_right hbern hpm.1
    _ ≤ ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ * (((k:ℝ) + 1) / M) ^ Λ :=
        mul_le_mul_of_nonneg_left hp_lt.le hfac0
    _ = (((k:ℝ) + 1) / M) ^ Λ * ((k:ℝ) / ((k:ℝ) + 1)) ^ Λ := by ring

end Comp


namespace L41Copy
end L41Copy


open LabeledHypergraph

lemma endpoints_subset_reps {n : ℕ} {E : Type} (H : LabeledHypergraph n E) (xs : MarkedState n) (e : E) :
    H.endpoints xs e ⊆ MarkedState.reps xs := by
  intro v hv
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩

lemma contract_loop {n : ℕ} {E : Type} (H : LabeledHypergraph n E) (xs : MarkedState n) (e : E) (c : Bool)
    (h : ¬ H.IsNonloop xs e) : H.contract xs e c = xs := by
  unfold IsNonloop at h
  push Not at h
  apply Subtype.ext
  funext v
  simp only [contract]
  split_ifs with hv
  · have hne : (H.endpoints xs e).Nonempty := ⟨_, hv⟩
    have hh := headOf_mem (H.endpoints xs e) hne c
    exact Finset.card_le_one.mp (by omega) _ hh _ hv
  · rfl

lemma K_contract_lt {n : ℕ} {E : Type} (H : LabeledHypergraph n E) (xs : MarkedState n) (e : E) (c : Bool)
    (h : H.IsNonloop xs e) : MarkedState.K (H.contract xs e c) < MarkedState.K xs := by
  unfold IsNonloop at h
  have hne : (H.endpoints xs e).Nonempty := Finset.card_pos.mp (by omega)
  set hd := headOf (H.endpoints xs e) hne c
  have hsub : MarkedState.reps (H.contract xs e c) ⊆
      insert hd (MarkedState.reps xs \ H.endpoints xs e) := by
    intro r hr
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hr
    simp only [contract]
    split_ifs with hv
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hv⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le hd (MarkedState.reps xs \ H.endpoints xs e)
  have h3 := Finset.card_sdiff_of_subset (endpoints_subset_reps H xs e)
  have h4 := Finset.card_le_card (endpoints_subset_reps H xs e)
  unfold MarkedState.K
  omega

section Chain

open HypergraphUnreliability.FPRAS.Discrete

variable {n : ℕ}

def Inv (w : VertexPair n) (st : MarkedState n × ℚ) : Prop :=
  w.1 ⊆ MarkedState.reps st.1 ∧ 0 ≤ st.2

def Good (st st' : MarkedState n × ℚ) (P : ℚ) : Prop :=
  (st'.1 = st.1 ∧ st'.2 = st.2 * P) ∨
    (MarkedState.K st'.1 < MarkedState.K st.1 ∧ st'.2 ≤ st.2)

lemma listprod_mem {l : List ℚ} (h : ∀ q ∈ l, 0 ≤ q ∧ q ≤ 1) : 0 ≤ l.prod ∧ l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self)
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons]
    exact ⟨mul_nonneg ha.1 hl.1, mul_le_one₀ ha.2 hl.1 hl.2⟩

lemma foldl_good {α : Type} (w : VertexPair n) (l : List α) (f : MarkedState n × ℚ → α → MarkedState n × ℚ)
    (μ : MarkedState n → α → ℚ) (hμ : ∀ xs a, 0 ≤ μ xs a ∧ μ xs a ≤ 1)
    (hstep : ∀ st a, Inv w st → Inv w (f st a) ∧ Good st (f st a) (μ st.1 a)) :
    ∀ st, Inv w st → Inv w (l.foldl f st) ∧ Good st (l.foldl f st) ((l.map (μ st.1)).prod) := by
  induction l with
  | nil => intro st h; exact ⟨h, Or.inl ⟨rfl, by simp⟩⟩
  | cons a l ih =>
    intro st hst
    obtain ⟨hinv1, hg1⟩ := hstep st a hst
    obtain ⟨hinv', hg'⟩ := ih (f st a) hinv1
    refine ⟨hinv', ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have hP := listprod_mem (l := l.map (μ (f st a).1)) (by
      intro q hq; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq; exact hμ _ b)
    rcases hg1 with ⟨he1, hw1⟩ | ⟨hk1, hw1⟩
    · rcases hg' with ⟨he2, hw2⟩ | ⟨hk2, hw2⟩
      · left
        refine ⟨he2.trans he1, ?_⟩
        rw [hw2, hw1, he1]; ring
      · right
        refine ⟨by rw [← he1]; exact hk2, ?_⟩
        rw [hw1] at hw2
        have := hμ st.1 a
        nlinarith [hst.2]
    · right
      rcases hg' with ⟨he2, hw2⟩ | ⟨hk2, hw2⟩
      · refine ⟨by rw [he2]; exact hk1, ?_⟩
        rw [hw2]
        nlinarith [hinv1.2]
      · exact ⟨hk2.trans hk1, hw2.trans hw1⟩

variable (x : RawInstance)

def killMult (w : VertexPair x.n) (xs : MarkedState x.n) (e : Fin x.edges.length) (c : Bool) : ℚ :=
  if x.hypergraph.IsKilling w xs e c then y x e else 1

lemma killMult_mem (w : VertexPair x.n) (xs : MarkedState x.n) (e : Fin x.edges.length) (c : Bool) :
    0 ≤ killMult x w xs e c ∧ killMult x w xs e c ≤ 1 := by
  unfold killMult; split_ifs
  · exact ⟨y_nonneg' x e, y_le_one x e⟩
  · norm_num

lemma stepState_good (w : VertexPair x.n) (st : MarkedState x.n × ℚ) (hst : Inv w st)
    (e : Fin x.edges.length) (c : Bool) (J : ℕ) :
    Inv w (stepState x w st e c J) ∧ Good st (stepState x w st e c J) (killMult x w st.1 e c) := by
  unfold stepState killMult
  by_cases hk : x.hypergraph.IsKilling w st.1 e c
  · rw [if_pos hk, if_pos hk]
    exact ⟨⟨hst.1, mul_nonneg hst.2 (y_nonneg' x e)⟩, Or.inl ⟨rfl, rfl⟩⟩
  · rw [if_neg hk, if_neg hk]
    split_ifs with hr
    · by_cases hnl : x.hypergraph.IsNonloop st.1 e
      · have hsub : w.1 ⊆ MarkedState.reps (x.hypergraph.contract st.1 e c) := by
          by_contra hc; exact hk ⟨hnl, hc⟩
        exact ⟨⟨hsub, hst.2⟩, Or.inr ⟨K_contract_lt _ _ _ _ hnl, le_rfl⟩⟩
      · rw [contract_loop _ _ _ _ hnl]
        exact ⟨hst, Or.inl ⟨rfl, by ring⟩⟩
    · exact ⟨hst, Or.inl ⟨rfl, by ring⟩⟩

def roundMult (w : VertexPair x.n) (xs : MarkedState x.n) : ℚ :=
  ((List.finRange x.edges.length).map (fun e =>
    (([false, true] : List Bool).map (fun c => killMult x w xs e c)).prod)).prod

lemma round_good (w : VertexPair x.n) (ω : ℕ → Bool) (off s : ℕ) (st : MarkedState x.n × ℚ)
    (hst : Inv w st) :
    Inv w (Discrete.round x w ω off s st) ∧ Good st (Discrete.round x w ω off s st) (roundMult x w st.1) := by
  unfold Discrete.round roundMult
  apply foldl_good w _ _ (fun xs e => (([false, true] : List Bool).map (fun c => killMult x w xs e c)).prod)
  · intro xs e
    apply listprod_mem
    intro q hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    exact killMult_mem x w xs e c
  · intro st e hst
    apply foldl_good w _ _ (fun xs c => killMult x w xs e c)
    · intro xs c; exact killMult_mem x w xs e c
    · intro st c hst; exact stepState_good x w st hst e c _
    · exact hst
  · exact hst

end Chain


section Bound

open HypergraphUnreliability.FPRAS.Discrete

variable (x : RawInstance)

lemma ite_pow_eq (P : Prop) [Decidable P] (a : ℚ) : (if P then a else 1) = a ^ (if P then 1 else 0) := by
  split_ifs <;> simp

def cutProd (S : Finset (Fin x.n)) : ℚ := ∏ e ∈ x.hypergraph.cutSet S, y x e

lemma cutProd_nonneg (S : Finset (Fin x.n)) : 0 ≤ cutProd x S :=
  Finset.prod_nonneg (fun e _ => y_nonneg' x e)

lemma roundMult_le (w : VertexPair x.n) (xs : MarkedState x.n) (a b : Fin x.n) (hw : w.1 = {a, b})
    (hab : a ≠ b) :
    roundMult x w xs ≤ cutProd x (MarkedState.block xs a) * cutProd x (MarkedState.block xs b) := by
  unfold roundMult
  rw [← Fin.prod_univ_def (fun e => (([false, true] : List Bool).map (fun c => killMult x w xs e c)).prod)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  unfold cutProd LabeledHypergraph.cutSet
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro e _
    exact mul_nonneg (killMult_mem x w xs e false).1 (killMult_mem x w xs e true).1
  · intro e _
    have hk := HypergraphUnreliability.FPRAS.L41.kill_count_ge x.hypergraph xs w a b hw hab e
    unfold killMult
    rw [ite_pow_eq, ite_pow_eq (x.hypergraph.IsKilling w xs e true), ite_pow_eq,
      ite_pow_eq (x.hypergraph.Crosses e (MarkedState.block xs b)), ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one (y_nonneg' x e) (y_le_one x e) hk

lemma cutProd_pow_le (S : Finset (Fin x.n)) (hS : S ∈ LabeledHypergraph.nontrivialCuts x.n) :
    ((cutProd x S : ℚ) : ℝ) ^ (2 * L x) ≤ compTarget x := by
  have hS' : LabeledHypergraph.IsNontrivialCut S := (Finset.mem_filter.mp hS).2
  unfold compTarget LabeledHypergraph.unreliability
  refine le_trans ?_ (prodProb_mono_event (compProb x) (compProb_mem x)
    (fun D => x.hypergraph.cutSet S ⊆ D) _ ?_)
  · rw [prodProb_superset]
    unfold cutProd compProb
    push_cast
    rw [Finset.prod_pow]
  · intro D hD
    refine ⟨S, hS', fun e he hcr => he (hD ?_)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcr⟩

lemma compTarget_nonneg : 0 ≤ compTarget x := prodProb_nonneg _ (compProb_mem x) _

lemma compTarget_le_one : compTarget x ≤ 1 := prodProb_le_one _ (compProb_mem x) _

lemma roundMult_pow_le (w : VertexPair x.n) (xs : MarkedState x.n) (hsub : w.1 ⊆ MarkedState.reps xs) :
    ((roundMult x w xs : ℚ) : ℝ) ^ (L x) ≤ compTarget x := by
  obtain ⟨a, b, hab, hw⟩ := Finset.card_eq_two.mp w.2
  have ha : a ∈ MarkedState.reps xs := hsub (by rw [hw]; simp)
  have hb : b ∈ MarkedState.reps xs := hsub (by rw [hw]; simp)
  have hA := cutProd_pow_le x _ (HypergraphUnreliability.FPRAS.L41.block_nontrivial xs a b hab ha hb)
  have hB := cutProd_pow_le x _ (HypergraphUnreliability.FPRAS.L41.block_nontrivial xs b a hab.symm hb ha)
  have hR := roundMult_le x w xs a b hw hab
  have hR0 : 0 ≤ roundMult x w xs := by
    unfold roundMult
    apply (listprod_mem _).1
    intro q hq
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
    apply listprod_mem
    intro q hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
    exact killMult_mem x w xs e c
  have hR0' : (0:ℝ) ≤ ((roundMult x w xs : ℚ) : ℝ) := by exact_mod_cast hR0
  have hGA : (0:ℝ) ≤ ((cutProd x (MarkedState.block xs a) : ℚ) : ℝ) := by
    exact_mod_cast cutProd_nonneg x _
  have hGB : (0:ℝ) ≤ ((cutProd x (MarkedState.block xs b) : ℚ) : ℝ) := by
    exact_mod_cast cutProd_nonneg x _
  have hR' : ((roundMult x w xs : ℚ) : ℝ) ≤ ((cutProd x (MarkedState.block xs a) : ℚ) : ℝ) *
      ((cutProd x (MarkedState.block xs b) : ℚ) : ℝ) := by exact_mod_cast hR
  set R : ℝ := ((roundMult x w xs : ℚ) : ℝ)
  set GA : ℝ := ((cutProd x (MarkedState.block xs a) : ℚ) : ℝ)
  set GB : ℝ := ((cutProd x (MarkedState.block xs b) : ℚ) : ℝ)
  have hu := compTarget_nonneg x
  have h2 : (R ^ L x) ^ 2 ≤ (compTarget x) ^ 2 := by
    rw [← pow_mul, mul_comm, sq]
    calc R ^ (2 * L x) ≤ (GA * GB) ^ (2 * L x) := pow_le_pow_left₀ hR0' hR' _
      _ = GA ^ (2 * L x) * GB ^ (2 * L x) := mul_pow _ _ _
      _ ≤ compTarget x * compTarget x := mul_le_mul hA hB (pow_nonneg hGB _) hu
  exact (pow_le_pow_iff_left₀ (pow_nonneg hR0' _) hu (by norm_num)).mp h2

lemma chain_inv (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) (l : List ℕ) :
    ∀ st : MarkedState x.n × ℚ, Inv w st →
      Inv w (l.foldl (fun st s => Discrete.round x w ω off s st) st) ∧
      MarkedState.K (l.foldl (fun st s => Discrete.round x w ω off s st) st).1 ≤ MarkedState.K st.1 ∧
      ∃ q : ℕ, l.length ≤ q + (MarkedState.K st.1 -
          MarkedState.K (l.foldl (fun st s => Discrete.round x w ω off s st) st).1) ∧
        (((l.foldl (fun st s => Discrete.round x w ω off s st) st).2 : ℚ) : ℝ) ^ (L x) ≤
          ((st.2 : ℚ) : ℝ) ^ (L x) * (compTarget x) ^ q := by
  induction l with
  | nil => intro st h; exact ⟨h, le_rfl, 0, by simp, by simp⟩
  | cons s l ih =>
    intro st hst
    obtain ⟨hinv1, hg1⟩ := round_good x w ω off s st hst
    simp only [List.foldl_cons, List.length_cons]
    set st1 := Discrete.round x w ω off s st
    obtain ⟨hinv', hK', q, hq, hW⟩ := ih st1 hinv1
    have hu0 := compTarget_nonneg x
    have hu1 := compTarget_le_one x
    refine ⟨hinv', ?_, ?_⟩
    · rcases hg1 with ⟨he, -⟩ | ⟨hk, -⟩
      · rw [← he]; exact hK'
      · omega
    · rcases hg1 with ⟨he, hw⟩ | ⟨hk, hw⟩
      · refine ⟨q + 1, by rw [he] at hq; omega, ?_⟩
        rw [hw] at hW
        have hR := roundMult_pow_le x w st.1 hst.1
        have hs0 : (0:ℝ) ≤ ((st.2 : ℚ) : ℝ) ^ (L x) := pow_nonneg (by exact_mod_cast hst.2) _
        calc _ ≤ (((st.2 * roundMult x w st.1 : ℚ)) : ℝ) ^ (L x) * compTarget x ^ q := by
              rw [← he] at hW ⊢; exact hW
          _ = ((st.2 : ℚ) : ℝ) ^ (L x) * ((roundMult x w st.1 : ℚ) : ℝ) ^ (L x) * compTarget x ^ q := by
              push_cast; ring
          _ ≤ ((st.2 : ℚ) : ℝ) ^ (L x) * compTarget x * compTarget x ^ q := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu0 _)
              exact mul_le_mul_of_nonneg_left hR hs0
          _ = ((st.2 : ℚ) : ℝ) ^ (L x) * compTarget x ^ (q + 1) := by ring
      · refine ⟨q, by omega, ?_⟩
        refine le_trans hW (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0 _))
        apply pow_le_pow_left₀ (by exact_mod_cast hinv1.2)
        exact_mod_cast hw

end Bound


section Final

open HypergraphUnreliability.FPRAS.Discrete

lemma real_key (W u : ℝ) (L q d β : ℕ) (hW : 0 ≤ W) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hWL : W ^ L ≤ u ^ q)
    (hq : L ≤ q + d) (hdL : d < L) (hβ : β * d ≤ L) (hlow : 0 < u → (1/2 : ℝ) ^ β ≤ u) :
    W ≤ 2 * u := by
  by_contra h
  push Not at h
  have hLq : u ^ q ≤ u ^ (L - d) := pow_le_pow_of_le_one hu0 hu1 (by omega)
  have h1 : (2 * u) ^ L < W ^ L := pow_lt_pow_left₀ h (by positivity) (by omega)
  rcases eq_or_lt_of_le hu0 with h0 | hpos
  · have h00 : u ^ (L - d) = 0 := by rw [← h0]; exact zero_pow (by omega)
    have hWpos : 0 < W := by linarith
    have := pow_pos hWpos L
    linarith
  · have hl := hlow hpos
    have hud : ((1/2 : ℝ) ^ β) ^ d ≤ u ^ d := pow_le_pow_left₀ (by positivity) hl d
    have h2 : (2:ℝ) ^ (β * d) ≤ (2:ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hβ
    have hsplit : (2 * u) ^ L = (2:ℝ) ^ L * u ^ d * u ^ (L - d) := by
      rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
    have hpos' : 0 < u ^ (L - d) := pow_pos hpos _
    have h3 : (2:ℝ) ^ L * u ^ d < 1 := by
      have : (2:ℝ) ^ L * u ^ d * u ^ (L - d) < 1 * u ^ (L - d) := by
        rw [← hsplit, one_mul]; linarith
      exact lt_of_mul_lt_mul_right this hpos'.le
    have h4 : (1:ℝ) ≤ (2:ℝ) ^ L * u ^ d := by
      calc (1:ℝ) = (2:ℝ) ^ (β * d) * ((1/2 : ℝ) ^ β) ^ d := by
            rw [← pow_mul, ← mul_pow]; norm_num
        _ ≤ (2:ℝ) ^ L * u ^ d := mul_le_mul h2 hud (by positivity) (by positivity)
    linarith

variable (x : RawInstance)

lemma compTarget_ge_cut (S : Finset (Fin x.n)) (hS : LabeledHypergraph.IsNontrivialCut S) :
    ∏ e ∈ x.hypergraph.cutSet S, compProb x e ≤ compTarget x := by
  unfold compTarget LabeledHypergraph.unreliability
  refine le_trans ?_ (prodProb_mono_event (compProb x) (compProb_mem x)
    (fun D => x.hypergraph.cutSet S ⊆ D) _ ?_)
  · rw [prodProb_superset]
  · intro D hD
    refine ⟨S, hS, fun e he hcr => he (hD ?_)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcr⟩

lemma compProb_ge_half_pow (hx : x.Valid) (hn : 1 ≤ x.n) (e : Fin x.edges.length)
    (hpos : 0 < compProb x e) : (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) ≤ compProb x e := by
  have hL : 0 < L x := by unfold L; nlinarith
  have hle := compProb_le x hx hL e
  have hnum : numOf x e ≠ 0 := by
    intro h0
    have : x.failProb e = 0 := by rw [failProb_eq, h0]; simp
    linarith
  have hge := compProb_ge x hx hn e
  have hm : (1:ℝ) ≤ m x := by
    unfold m; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos e).ne'
  have hε1 : ((x.ε.val : ℚ) : ℝ) ≤ 1 := by
    unfold Frac.val
    have := hx.ε_lt; have hd := hx.ε_den
    push_cast
    rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast this.le
  have hε0 : 0 ≤ ((x.ε.val : ℚ) : ℝ) := by
    unfold Frac.val; push_cast; positivity
  have ht : ((x.ε.val : ℚ) : ℝ) / (8 * (m x : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hexp : (1/2 : ℝ) ≤ Real.exp (-(((x.ε.val : ℚ) : ℝ) / (8 * (m x : ℝ)))) := by
    have := Real.add_one_le_exp (-(((x.ε.val : ℚ) : ℝ) / (8 * (m x : ℝ))))
    linarith
  have hden : (0:ℝ) < denOf x e := by exact_mod_cast den_pos x hx e
  have hp : (1/2 : ℝ) ^ (Nat.size (denOf x e)) ≤ x.failProb e := by
    rw [failProb_eq, one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : (denOf x e : ℝ) < 2 ^ Nat.size (denOf x e) := by exact_mod_cast Nat.lt_size_self _
    have h2 : (1:ℝ) ≤ numOf x e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnum
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith
  have hp0 := (failProb_mem x hx e).1
  calc (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) ≤ (1/2) * (1/2 : ℝ) ^ (Nat.size (denOf x e)) := by
        rw [pow_add]; nlinarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (Nat.size (denOf x e))]
    _ ≤ Real.exp (-(((x.ε.val : ℚ) : ℝ) / (8 * (m x : ℝ)))) * x.failProb e :=
        mul_le_mul hexp hp (by positivity) (by positivity)
    _ ≤ compProb x e := hge

lemma compTarget_lower (hx : x.Valid) (hn : 1 ≤ x.n) (hpos : 0 < compTarget x) :
    (1/2 : ℝ) ^ (β x) ≤ compTarget x := by
  have hex : ∃ D, x.hypergraph.Disconnected D ∧ 0 < LabeledHypergraph.failureMass (compProb x) D := by
    by_contra hcon
    push Not at hcon
    have : compTarget x ≤ 0 := by
      unfold compTarget LabeledHypergraph.unreliability LabeledHypergraph.prodProb
      exact Finset.sum_nonpos (fun D _ => by split_ifs with h; exact hcon D h; exact le_rfl)
    linarith
  obtain ⟨D, ⟨S, hS, hcr⟩, hfm⟩ := hex
  have hsub : x.hypergraph.cutSet S ⊆ D := by
    intro e he
    by_contra hD
    exact hcr e hD (Finset.mem_filter.mp he).2
  have hne : ∏ e ∈ D, compProb x e ≠ 0 := by
    intro h0; unfold LabeledHypergraph.failureMass at hfm; rw [h0, zero_mul] at hfm
    exact lt_irrefl _ hfm
  have hposD : ∀ e ∈ D, 0 < compProb x e := by
    intro e he
    exact lt_of_le_of_ne (compProb_mem x e).1 (Ne.symm ((Finset.prod_ne_zero_iff.mp hne) e he))
  refine le_trans ?_ (compTarget_ge_cut x S hS)
  have hf : ∀ e, (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) ≤ 1 := fun e => pow_le_one₀ (by norm_num) (by norm_num)
  have hf0 : ∀ e, (0:ℝ) ≤ (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) := fun e => by positivity
  calc (1/2 : ℝ) ^ (β x) = ∏ e, (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) := by
        unfold β; rw [Finset.prod_pow_eq_pow_sum]
    _ = (∏ e ∈ Finset.univ \ x.hypergraph.cutSet S, (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2)) *
          ∏ e ∈ x.hypergraph.cutSet S, (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) :=
        (Finset.prod_sdiff (Finset.subset_univ _)).symm
    _ ≤ 1 * ∏ e ∈ x.hypergraph.cutSet S, (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun e _ => hf0 e))
        exact Finset.prod_le_one (fun e _ => hf0 e) (fun e _ => hf e)
    _ = ∏ e ∈ x.hypergraph.cutSet S, (1/2 : ℝ) ^ (Nat.size (denOf x e) + 2) := one_mul _
    _ ≤ ∏ e ∈ x.hypergraph.cutSet S, compProb x e :=
        Finset.prod_le_prod (fun e _ => hf0 e) (fun e he => compProb_ge_half_pow x hx hn e (hposD e (hsub he)))

lemma K_init : MarkedState.K (MarkedState.init : MarkedState x.n) = x.n := by
  unfold MarkedState.K MarkedState.reps MarkedState.init
  simp

lemma pair_bound (hx : x.Valid) (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) :
    0 ≤ pairValue x w ω off ∧ ((pairValue x w ω off : ℚ) : ℝ) ≤ 2 * compTarget x := by
  have hinit : Inv w ((MarkedState.init, 1) : MarkedState x.n × ℚ) := by
    refine ⟨?_, zero_le_one⟩
    intro v _
    unfold MarkedState.reps MarkedState.init
    simp
  obtain ⟨hinv, -, q, hq, hW⟩ := chain_inv x w ω off (List.range (L x)) _ hinit
  have hrun : runChain x w ω off =
      (List.range (L x)).foldl (fun st s => Discrete.round x w ω off s st) (MarkedState.init, 1) := rfl
  rw [← hrun] at hinv hq hW
  rw [K_init] at hq
  simp only [List.length_range, Rat.cast_one, one_pow, one_mul] at hq hW
  set st := runChain x w ω off
  have hK2 : 2 ≤ MarkedState.K st.1 := by
    have := Finset.card_le_card hinv.1
    rw [w.2] at this; exact this
  have hKn : MarkedState.K st.1 ≤ x.n := by
    unfold MarkedState.K MarkedState.reps
    exact (Finset.card_le_univ _).trans (by simp)
  have hn : 1 ≤ x.n := by omega
  have hLn : x.n ≤ L x := by unfold L; nlinarith
  have hW0 : (0:ℝ) ≤ ((st.2 : ℚ) : ℝ) := by exact_mod_cast hinv.2
  have hkey := real_key ((st.2 : ℚ) : ℝ) (compTarget x) (L x) q (x.n - 2) (β x) hW0
    (compTarget_nonneg x) (compTarget_le_one x) hW (by omega) (by omega)
    (by unfold L; have : β x * (x.n - 2) ≤ β x * x.n := Nat.mul_le_mul_left _ (by omega)
        nlinarith)
    (compTarget_lower x hx hn)
  have hC : 1 ≤ (MarkedState.K st.1).choose 2 := Nat.choose_pos hK2
  have hpv : pairValue x w ω off = st.2 / (((MarkedState.K st.1).choose 2 : ℕ) : ℚ) := rfl
  have hCq : (1:ℚ) ≤ (((MarkedState.K st.1).choose 2 : ℕ) : ℚ) := by exact_mod_cast hC
  refine ⟨by rw [hpv]; exact div_nonneg hinv.2 (by positivity), ?_⟩
  have : pairValue x w ω off ≤ st.2 := by
    rw [hpv]; exact div_le_self hinv.2 hCq
  have : ((pairValue x w ω off : ℚ) : ℝ) ≤ ((st.2 : ℚ) : ℝ) := by exact_mod_cast this
  linarith

lemma inner_count (n j : ℕ) : ∑ i ∈ Finset.range n, (if i < j then 1 else 0) = min j n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

lemma count_pairs (n : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, (if a < b then 1 else 0) = n.choose 2 := by
  have h1 : ∀ a b : Fin n, (if a < b then 1 else 0) = (if a.val < b.val then 1 else 0 : ℕ) := by
    intro a b
    by_cases h : a < b
    · rw [if_pos h, if_pos (Fin.lt_iff_val_lt_val.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (Fin.lt_iff_val_lt_val.mpr h'))]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin n, if i.val < j then 1 else 0) n]
  have h2 : ∀ j, (∑ i : Fin n, if i.val < j then 1 else 0) = min j n := by
    intro j
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then 1 else 0) n, inner_count]
  simp_rw [h2]
  have h3 : ∑ j ∈ Finset.range n, min j n = ∑ j ∈ Finset.range n, j :=
    Finset.sum_congr rfl (fun j hj => by rw [Finset.mem_range] at hj; omega)
  rw [h3, Nat.choose_two_right, ← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ (by norm_num)]

theorem sample_bound_main (hx : x.Valid) (ω : ℕ → Bool) (off : ℕ) :
    0 ≤ sampleValue x ω off ∧
      ((sampleValue x ω off : ℚ) : ℝ) ≤ 2 * (N x : ℝ) * compTarget x := by
  constructor
  · unfold sampleValue
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    split_ifs
    · exact (pair_bound x hx _ ω _).1
    · exact le_rfl
  · have hcast : ((sampleValue x ω off : ℚ) : ℝ) = ∑ a : Fin x.n, ∑ b : Fin x.n,
        (((if h : a < b then
          pairValue x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ ω (off + (a.val * x.n + b.val) * chainBits x)
          else 0 : ℚ)) : ℝ) := by
      unfold sampleValue; push_cast; rfl
    rw [hcast]
    calc _ ≤ ∑ a : Fin x.n, ∑ b : Fin x.n, (if a < b then 2 * compTarget x else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          split_ifs with h
          · exact (pair_bound x hx _ ω _).2
          · simp
      _ = ∑ a : Fin x.n, ∑ b : Fin x.n, ((if a < b then 1 else 0 : ℕ) : ℝ) * (2 * compTarget x) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          split_ifs <;> simp
      _ = 2 * (N x : ℝ) * compTarget x := by
          simp_rw [← Finset.sum_mul]
          simp_rw [← Nat.cast_sum]
          rw [count_pairs]
          unfold N; ring

end Final

end HypergraphUnreliability.FPRAS.A2

open HypergraphUnreliability.FPRAS in
theorem solution (x : RawInstance) (hx : x.Valid) (ω : ℕ → Bool) (off : ℕ) :
    0 ≤ Discrete.sampleValue x ω off ∧
      ((Discrete.sampleValue x ω off : ℚ) : ℝ) ≤ 2 * (Discrete.N x : ℝ) * Discrete.compTarget x :=
  HypergraphUnreliability.FPRAS.A2.sample_bound_main x hx ω off
