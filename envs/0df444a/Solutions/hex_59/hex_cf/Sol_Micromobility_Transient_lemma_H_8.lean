-- Prove2me | solution 1 for Micromobility.Transient.lemma_H_8
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:46:24.002265+00:00
-- url     : https://prove2.me/submissions/1b9b6027-b24b-48e8-9543-66607a9de160

import Mathlib
import Definitions.hex_44.hex_72.Def_Micromobility_Transient_Setting

namespace Micromobility.Transient

open Finset Filter Topology

/- The action-space and transshipment arguments below follow the corresponding
   auxiliary lemmas in the verified Prove2Me proof of Proposition H.3. -/

private abbrev ActVec {ê : ℕ} (M : Model ê) :=
  (∀ e : Fin ê, Fin (M.U e + 1) → ℝ) × (Fin ê → ℝ)

private def toAction {ê : ℕ} (M : Model ê) (v : ActVec M) : Action ê where
  d := fun e d => if h : d ≤ M.U e then v.1 e ⟨d, Nat.lt_succ_of_le h⟩ else 0
  r := v.2

private def ofAction {ê : ℕ} (M : Model ê) (a : Action ê) : ActVec M :=
  (fun e b => a.d e b.val, a.r)

private lemma toAction_ofAction {ê : ℕ} (M : Model ê) {a : Action ê} (ha : M.InA a) :
    toAction M (ofAction M a) = a := by
  cases a with
  | mk ad ar =>
    simp only [toAction, ofAction, Action.mk.injEq, and_true]
    ext e d
    split_ifs with h
    · rfl
    · exact (ha.support e d (Or.inr (by omega))).symm

private lemma continuous_toAction_d {ê : ℕ} (M : Model ê) (e : Fin ê) (d : ℕ) :
    Continuous (fun v : ActVec M => (toAction M v).d e d) := by
  simp only [toAction]
  by_cases h : d ≤ M.U e
  · simp only [dif_pos h]
    exact (continuous_apply (⟨d, Nat.lt_succ_of_le h⟩ : Fin (M.U e + 1))).comp
      ((continuous_apply e).comp continuous_fst)
  · simp only [dif_neg h]
    exact continuous_const

private lemma continuous_toAction_r {ê : ℕ} (M : Model ê) (e : Fin ê) :
    Continuous (fun v : ActVec M => (toAction M v).r e) :=
  (continuous_apply e).comp continuous_snd

private def actSet {ê : ℕ} (M : Model ê) : Set (ActVec M) :=
  { v | M.InA (toAction M v) }

private lemma ofAction_mem_actSet {ê : ℕ} (M : Model ê) {a : Action ê} (ha : M.InA a) :
    ofAction M a ∈ actSet M := by
  show M.InA (toAction M (ofAction M a))
  rw [toAction_ofAction M ha]
  exact ha

private lemma n_nonneg {ê : ℕ} (M : Model ê) : 0 ≤ M.n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma n_pos_of_elem {ê : ℕ} (M : Model ê) (hM : M.Standing) (e : Fin ê) : 0 < M.n := by
  have h1 : (1 : ℝ) ≤ (M.nst e : ℝ) := by exact_mod_cast hM.nst_pos e
  have h2 : (M.nst e : ℝ) ≤ M.n :=
    Finset.single_le_sum (fun i _ => Nat.cast_nonneg (M.nst i)) (Finset.mem_univ e)
  linarith

private lemma nst_div_n_le_one {ê : ℕ} (M : Model ê) (hM : M.Standing) (e : Fin ê) :
    (M.nst e : ℝ) / M.n ≤ 1 := by
  have hn : 0 < M.n := n_pos_of_elem M hM e
  rw [div_le_one hn]
  exact Finset.single_le_sum (fun i _ => Nat.cast_nonneg (M.nst i)) (Finset.mem_univ e)

private lemma actSet_nonempty {ê : ℕ} (M : Model ê) (hM : M.Standing) : (actSet M).Nonempty := by
  refine ⟨(fun e b => if b.val = M.L e then (M.nst e : ℝ) / M.n else 0, fun e => M.Lr e), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e d
    simp only [toAction]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (n_nonneg M)
    · exact le_rfl
    · exact le_rfl
  · intro e d hd
    have hLU := hM.L_le_U e
    simp only [toAction]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  · intro e
    have hLU := hM.L_le_U e
    rw [Finset.sum_eq_single (M.L e)]
    · simp [toAction, hLU]
    · intro b _ hb
      simp only [toAction]
      split_ifs with h1
      · simp
      · rfl
    · intro hmem
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩) hmem
  · intro e; exact le_rfl
  · intro e; exact hM.Lr_le_Ur e

private lemma mem_actSet_iff {ê : ℕ} (M : Model ê) (v : ActVec M) :
    v ∈ actSet M ↔
      (∀ e (b : Fin (M.U e + 1)), 0 ≤ v.1 e b) ∧
      (∀ e (b : Fin (M.U e + 1)), b.val < M.L e → v.1 e b = 0) ∧
      (∀ e, ∑ d ∈ Icc (M.L e) (M.U e), (toAction M v).d e d = (M.nst e : ℝ) / M.n) ∧
      (∀ e, M.Lr e ≤ v.2 e) ∧
      (∀ e, v.2 e ≤ M.Ur e) := by
  constructor
  · intro hv
    refine ⟨fun e b => ?_, fun e b hb => ?_, hv.mass, hv.r_ge, hv.r_le⟩
    · have := hv.nonneg e b.val
      simpa [toAction, Nat.le_of_lt_succ b.isLt] using this
    · have := hv.support e b.val (Or.inl hb)
      simpa [toAction, Nat.le_of_lt_succ b.isLt] using this
  · rintro ⟨hnn, hsupp, hmass, hrge, hrle⟩
    refine ⟨fun e d => ?_, fun e d hd => ?_, hmass, hrge, hrle⟩
    · simp only [toAction]
      split_ifs with h
      · exact hnn e ⟨d, Nat.lt_succ_of_le h⟩
      · exact le_rfl
    · simp only [toAction]
      split_ifs with h
      · rcases hd with hlt | hgt
        · exact hsupp e ⟨d, Nat.lt_succ_of_le h⟩ hlt
        · omega
      · rfl

private lemma actSet_isClosed {ê : ℕ} (M : Model ê) : IsClosed (actSet M) := by
  have heq : actSet M =
      (⋂ e, ⋂ b : Fin (M.U e + 1), {v : ActVec M | 0 ≤ v.1 e b}) ∩
      (⋂ e, ⋂ b : Fin (M.U e + 1), ⋂ (_ : b.val < M.L e), {v : ActVec M | v.1 e b = 0}) ∩
      (⋂ e, {v : ActVec M | ∑ d ∈ Icc (M.L e) (M.U e), (toAction M v).d e d = (M.nst e : ℝ) / M.n}) ∩
      (⋂ e, {v : ActVec M | M.Lr e ≤ v.2 e}) ∩
      (⋂ e, {v : ActVec M | v.2 e ≤ M.Ur e}) := by
    ext v; simp [mem_actSet_iff, and_assoc]
  rw [heq]
  refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_)
  · exact isClosed_iInter fun e => isClosed_iInter fun b =>
      isClosed_le continuous_const ((continuous_apply b).comp ((continuous_apply e).comp continuous_fst))
  · exact isClosed_iInter fun e => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply b).comp ((continuous_apply e).comp continuous_fst)) continuous_const
  · exact isClosed_iInter fun e =>
      isClosed_eq (continuous_finsetSum _ fun d _ => continuous_toAction_d M e d) continuous_const
  · exact isClosed_iInter fun e =>
      isClosed_le continuous_const ((continuous_apply e).comp continuous_snd)
  · exact isClosed_iInter fun e =>
      isClosed_le ((continuous_apply e).comp continuous_snd) continuous_const

private lemma actSet_isCompact {ê : ℕ} (M : Model ê) (hM : M.Standing) : IsCompact (actSet M) := by
  let box : Set (ActVec M) :=
    (Set.univ.pi fun e : Fin ê => Set.univ.pi fun _ : Fin (M.U e + 1) => Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun e : Fin ê => Set.Icc (M.Lr e) (M.Ur e))
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset (actSet_isClosed M) ?_
  intro v hv
  refine ⟨fun e _ b _ => ?_, fun e _ => ⟨hv.r_ge e, hv.r_le e⟩⟩
  have hbU : b.val ≤ M.U e := Nat.le_of_lt_succ b.isLt
  have h0 : 0 ≤ v.1 e b := by
    have := hv.nonneg e b.val
    simpa [toAction, hbU] using this
  refine ⟨h0, ?_⟩
  by_cases hL : b.val < M.L e
  · have hzero := hv.support e b.val (Or.inl hL)
    have : v.1 e b = 0 := by simpa [toAction, hbU] using hzero
    linarith
  · push Not at hL
    have hmem : b.val ∈ Icc (M.L e) (M.U e) := Finset.mem_Icc.mpr ⟨hL, hbU⟩
    have hle : (toAction M v).d e b.val ≤ ∑ d ∈ Icc (M.L e) (M.U e), (toAction M v).d e d :=
      Finset.single_le_sum (fun d _ => hv.nonneg e d) hmem
    have hval : (toAction M v).d e b.val = v.1 e b := by simp [toAction, hbU]
    rw [hval, hv.mass e] at hle
    exact hle.trans (nst_div_n_le_one M hM e)

section Transship

variable {ι κ : Type*} [Fintype ι]

private lemma transshipCost_nonneg [DecidableEq ι] (cost : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ cost i j)
    (y : ι → ι → ℝ) (hy : ∀ i j, 0 ≤ y i j) : 0 ≤ transshipCost cost y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hc i j) (hy i j)

private lemma transshipValue_nonneg [DecidableEq ι] (cost : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ cost i j)
    (node : κ → ι) (b : κ → ℝ) : 0 ≤ transshipValue cost node b := by
  apply Real.sInf_nonneg
  rintro v ⟨y, hy, rfl⟩
  exact transshipCost_nonneg cost hc y hy.1

private lemma transshipValue_le [DecidableEq ι] (cost : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ cost i j)
    (node : κ → ι) (b : κ → ℝ) (y : ι → ι → ℝ) (hy : TransshipFeasible node b y) :
    transshipValue cost node b ≤ transshipCost cost y :=
  csInf_le ⟨0, by rintro v ⟨y, hy, rfl⟩; exact transshipCost_nonneg cost hc y hy.1⟩ ⟨y, hy, rfl⟩

private lemma transshipCost_add [DecidableEq ι] (cost : ι → ι → ℝ) (y z : ι → ι → ℝ) :
    transshipCost cost (y + z) = transshipCost cost y + transshipCost cost z := by
  unfold transshipCost
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma feasible_add {node : κ → ι} {b b' : κ → ℝ} {y z : ι → ι → ℝ}
    (hy : TransshipFeasible node b y) (hz : TransshipFeasible node b' z) :
    TransshipFeasible node (b + b') (y + z) := by
  refine ⟨fun i j => add_nonneg (hy.1 i j) (hz.1 i j), fun k => ?_⟩
  simp only [Pi.add_apply]
  rw [← hy.2 k, ← hz.2 k, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma feasible_zero (node : κ → ι) : TransshipFeasible node (0 : κ → ℝ) (0 : ι → ι → ℝ) :=
  ⟨fun _ _ => le_rfl, fun _ => by simp⟩

private noncomputable def hubFlow [DecidableEq ι] [Fintype κ] (node : κ → ι) (o : ι) (b : κ → ℝ) :
    ι → ι → ℝ :=
  fun i j =>
    (if j = o then ∑ k, (if i = node k then max (b k) 0 else 0) else 0) +
    (if i = o then ∑ k, (if j = node k then max (-b k) 0 else 0) else 0)

private lemma hubFlow_feasible [DecidableEq ι] [Fintype κ] (node : κ → ι)
    (hinj : Function.Injective node) (o : ι) (ho : ∀ k, node k ≠ o) (b : κ → ℝ) :
    TransshipFeasible node b (hubFlow node o b) := by
  refine ⟨fun i j => ?_, fun k => ?_⟩
  · unfold hubFlow
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp
      · exact le_rfl
    · split_ifs
      · exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp
      · exact le_rfl
  · have hs : ∀ (f : κ → ℝ), ∑ k', (if node k = node k' then f k' else 0) = f k := by
      intro f
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; rw [if_neg]; intro h; exact hk' (hinj h).symm
      · simp
    have hA : ∀ j, hubFlow node o b (node k) j = if j = o then max (b k) 0 else 0 := by
      intro j; unfold hubFlow; rw [if_neg (ho k), add_zero]
      split_ifs
      · exact hs _
      · rfl
    have hB : ∀ j, hubFlow node o b j (node k) = if j = o then max (-b k) 0 else 0 := by
      intro j; unfold hubFlow; rw [if_neg (ho k), zero_add]
      split_ifs
      · exact hs _
      · rfl
    simp only [hA, hB, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rcases le_total 0 (b k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private lemma hubFlow_cost_le [DecidableEq ι] [Fintype κ] (cost : ι → ι → ℝ)
    (hc : ∀ i j, 0 ≤ cost i j) (node : κ → ι) (o : ι) (b : κ → ℝ) :
    transshipCost cost (hubFlow node o b) ≤
      ∑ k, (cost (node k) o * max (b k) 0 + cost o (node k) * max (-b k) 0) := by
  have hnn : ∀ i j, 0 ≤ hubFlow node o b i j := by
    intro i j; unfold hubFlow
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp
      · exact le_rfl
    · split_ifs
      · exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp
      · exact le_rfl
  calc transshipCost cost (hubFlow node o b)
      ≤ ∑ i, ∑ j, cost i j * hubFlow node o b i j := by
        unfold transshipCost
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun j _ _ => mul_nonneg (hc i j) (hnn i j)
    _ = (∑ i, ∑ j, cost i j * (if j = o then ∑ k, (if i = node k then max (b k) 0 else 0) else 0)) +
        (∑ i, ∑ j, cost i j * (if i = o then ∑ k, (if j = node k then max (-b k) 0 else 0) else 0)) := by
        unfold hubFlow
        simp only [mul_add, Finset.sum_add_distrib]
    _ = (∑ k, cost (node k) o * max (b k) 0) + (∑ k, cost o (node k) * max (-b k) 0) := by
        congr 1
        · calc ∑ i, ∑ j, cost i j * (if j = o then ∑ k, (if i = node k then max (b k) 0 else 0) else 0)
              = ∑ i, cost i o * ∑ k, (if i = node k then max (b k) 0 else 0) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            _ = ∑ i, ∑ k, (if i = node k then cost i o * max (b k) 0 else 0) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            _ = ∑ k, ∑ i, (if i = node k then cost i o * max (b k) 0 else 0) := Finset.sum_comm
            _ = ∑ k, cost (node k) o * max (b k) 0 := by
                  refine Finset.sum_congr rfl fun k _ => by simp
        · calc ∑ i, ∑ j, cost i j * (if i = o then ∑ k, (if j = node k then max (-b k) 0 else 0) else 0)
              = ∑ j, ∑ i, (if i = o then cost i j * ∑ k, (if j = node k then max (-b k) 0 else 0) else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                    split_ifs <;> ring
            _ = ∑ j, cost o j * ∑ k, (if j = node k then max (-b k) 0 else 0) := by
                  refine Finset.sum_congr rfl fun j _ => by simp
            _ = ∑ j, ∑ k, (if j = node k then cost o j * max (-b k) 0 else 0) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            _ = ∑ k, ∑ j, (if j = node k then cost o j * max (-b k) 0 else 0) := Finset.sum_comm
            _ = ∑ k, cost o (node k) * max (-b k) 0 := by
                  refine Finset.sum_congr rfl fun k _ => by simp
    _ = ∑ k, (cost (node k) o * max (b k) 0 + cost o (node k) * max (-b k) 0) :=
        (Finset.sum_add_distrib).symm

private lemma transshipValue_le_const_mul_norm [DecidableEq ι] [Fintype κ]
    (cost : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ cost i j)
    (node : κ → ι) (hinj : Function.Injective node) (o : ι) (ho : ∀ k, node k ≠ o) (b : κ → ℝ) :
    transshipValue cost node b ≤ (∑ k, (cost (node k) o + cost o (node k))) * ‖b‖ := by
  calc transshipValue cost node b
      ≤ transshipCost cost (hubFlow node o b) :=
        transshipValue_le cost hc node b _ (hubFlow_feasible node hinj o ho b)
    _ ≤ ∑ k, (cost (node k) o * max (b k) 0 + cost o (node k) * max (-b k) 0) :=
        hubFlow_cost_le cost hc node o b
    _ ≤ ∑ k, (cost (node k) o + cost o (node k)) * ‖b‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hbk : |b k| ≤ ‖b‖ := norm_le_pi_norm b k
        have h1 : max (b k) 0 ≤ ‖b‖ := max_le ((le_abs_self _).trans hbk) (norm_nonneg b)
        have h2 : max (-b k) 0 ≤ ‖b‖ := max_le ((neg_le_abs _).trans hbk) (norm_nonneg b)
        have hc1 := hc (node k) o
        have hc2 := hc o (node k)
        nlinarith
    _ = (∑ k, (cost (node k) o + cost o (node k))) * ‖b‖ := (Finset.sum_mul _ _ _).symm

private lemma transshipValue_subadd [DecidableEq ι] [Fintype κ]
    (cost : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ cost i j)
    (node : κ → ι) (hinj : Function.Injective node) (o : ι) (ho : ∀ k, node k ≠ o)
    (b₁ b₂ : κ → ℝ) :
    transshipValue cost node (b₁ + b₂) ≤
      transshipValue cost node b₁ + transshipValue cost node b₂ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hne₁ : {v : ℝ | ∃ y, TransshipFeasible node b₁ y ∧ v = transshipCost cost y}.Nonempty :=
    ⟨_, hubFlow node o b₁, hubFlow_feasible node hinj o ho b₁, rfl⟩
  have hne₂ : {v : ℝ | ∃ y, TransshipFeasible node b₂ y ∧ v = transshipCost cost y}.Nonempty :=
    ⟨_, hubFlow node o b₂, hubFlow_feasible node hinj o ho b₂, rfl⟩
  obtain ⟨v₁, ⟨y₁, hy₁, rfl⟩, hv₁⟩ :=
    exists_lt_of_csInf_lt hne₁ (lt_add_of_pos_right (transshipValue cost node b₁) (half_pos hε))
  obtain ⟨v₂, ⟨y₂, hy₂, rfl⟩, hv₂⟩ :=
    exists_lt_of_csInf_lt hne₂ (lt_add_of_pos_right (transshipValue cost node b₂) (half_pos hε))
  have hle := transshipValue_le cost hc node (b₁ + b₂) (y₁ + y₂) (feasible_add hy₁ hy₂)
  rw [transshipCost_add] at hle
  linarith

private lemma transshipValue_continuous [DecidableEq ι] [Fintype κ]
    (cost : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ cost i j)
    (node : κ → ι) (hinj : Function.Injective node) (o : ι) (ho : ∀ k, node k ≠ o) :
    Continuous (transshipValue cost node) := by
  set K : ℝ := ∑ k, (cost (node k) o + cost o (node k))
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => add_nonneg (hc (node k) o) (hc o (node k))
  let Knn : NNReal := ⟨K, hK⟩
  refine (LipschitzWith.of_dist_le_mul (K := Knn) fun b₁ b₂ => ?_).continuous
  change dist (transshipValue cost node b₁) (transshipValue cost node b₂) ≤ K * dist b₁ b₂
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  constructor
  · have h := transshipValue_subadd cost hc node hinj o ho b₁ (b₂ - b₁)
    rw [add_sub_cancel] at h
    have hb := transshipValue_le_const_mul_norm cost hc node hinj o ho (b₂ - b₁)
    rw [norm_sub_rev] at hb
    linarith
  · have h := transshipValue_subadd cost hc node hinj o ho b₂ (b₁ - b₂)
    rw [add_sub_cancel] at h
    have hb := transshipValue_le_const_mul_norm cost hc node hinj o ho (b₁ - b₂)
    linarith

end Transship

private lemma flowCoeff_nonneg {ê : ℕ} (M : Model ê) (hM : M.Standing)
    (e1 e2 : Fin (2 * ê + 1)) : 0 ≤ M.flowCoeff e1 e2 := by
  unfold Model.flowCoeff
  linarith [hM.c_triangle e1 e2]

private lemma extNode_injective {ê : ℕ} : Function.Injective (Model.extNode (ê := ê)) := by
  intro x y h
  cases x with
  | inl e1 =>
    cases y with
    | inl e2 =>
      simp only [Model.extNode, Sum.elim_inl, chg, Fin.mk.injEq] at h
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr e2 =>
      simp only [Model.extNode, Sum.elim_inl, Sum.elim_inr, chg, dep, Fin.mk.injEq] at h
      omega
  | inr e1 =>
    cases y with
    | inl e2 =>
      simp only [Model.extNode, Sum.elim_inl, Sum.elim_inr, chg, dep, Fin.mk.injEq] at h
      omega
    | inr e2 =>
      simp only [Model.extNode, Sum.elim_inr, dep, Fin.mk.injEq] at h
      exact congrArg Sum.inr (Fin.ext (by omega))

private lemma extNode_ne_zero {ê : ℕ} (k : Fin ê ⊕ Fin ê) :
    Model.extNode k ≠ (0 : Fin (2 * ê + 1)) := by
  cases k with
  | inl e => simp [Model.extNode, chg, Fin.ext_iff]
  | inr e => simp [Model.extNode, dep, Fin.ext_iff]

private lemma continuous_Nhat {ê : ℕ} (M : Model ê) :
    Continuous (fun v : ActVec M => M.Nhat (toAction M v)) := by
  unfold Model.Nhat
  refine ((continuous_const.mul (continuous_finsetSum _ fun e _ =>
      continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_toAction_d M e b))).add
    (continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_toAction_r M e))).add
    (continuous_const.mul (continuous_finsetSum _ fun e _ =>
      continuous_finsetSum _ fun b _ => (continuous_toAction_d M e b).mul continuous_const))

section Transition

variable {ê : ℕ} (M : Model ê)

private abbrev Feasible := ↥(actSet M)

private def action (v : Feasible M) : Action ê := toAction M v.1

private lemma action_d_cont (e : Fin ê) (d : ℕ) :
    Continuous fun v : Feasible M => (action M v).d e d :=
  (continuous_toAction_d M e d).comp continuous_subtype_val

private lemma action_r_cont (e : Fin ê) :
    Continuous fun v : Feasible M => (action M v).r e :=
  (continuous_toAction_r M e).comp continuous_subtype_val

private lemma lam_cont (e : Fin ê) : Continuous fun v : Feasible M => M.lam (action M v) e := by
  unfold Model.lam
  exact continuous_const.mul (continuous_finsetSum _ fun e' _ => continuous_const.mul
    (continuous_finsetSum _ fun b _ => (action_d_cont M e' b).mul continuous_const))

private lemma lam_nonneg (hM : M.Standing) (v : Feasible M) (e : Fin ê) :
    0 ≤ M.lam (action M v) e := by
  unfold Model.lam
  refine mul_nonneg (mul_nonneg hM.q_nonneg (div_nonneg (n_nonneg M) (Nat.cast_nonneg _))) ?_
  refine Finset.sum_nonneg fun e' _ => mul_nonneg ?_ (Finset.sum_nonneg fun b _ =>
    mul_nonneg (v.2.nonneg e' b) (tsum_nonneg fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)))
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM.w_nonneg e' e)) (hM.w_sum_pos e').le

private lemma exists_lam_bound (hM : M.Standing) (e : Fin ê) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ v : Feasible M, M.lam (action M v) e ≤ R := by
  let : CompactSpace (Feasible M) := isCompact_iff_compactSpace.mp (actSet_isCompact M hM)
  obtain ⟨L, hL⟩ := (isCompact_range (lam_cont M e)).bddAbove
  exact ⟨max L 1, le_max_right .., fun v => (hL (Set.mem_range_self v)).trans (le_max_left ..)⟩

private noncomputable def poisBound (R : ℝ) (U d : ℕ) : ℝ := R ^ d / ((d - U).factorial : ℝ)

private lemma poisBound_nonneg {R : ℝ} (hR : 1 ≤ R) (U d : ℕ) :
    0 ≤ poisBound R U d := div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)

private lemma poisBound_summable (R : ℝ) (U : ℕ) :
    Summable fun d : ℕ => (d : ℝ) * poisBound R U d := by
  apply (summable_nat_add_iff U).mp
  have h0 := Real.summable_pow_div_factorial R
  have h1 : Summable fun j : ℕ => (j : ℝ) * (R ^ j / (j.factorial : ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    refine (h0.mul_left R).congr fun j => ?_
    change R * (R ^ j / (j.factorial : ℝ)) =
      ((j + 1 : ℕ) : ℝ) * (R ^ (j + 1) / ((j + 1).factorial : ℝ))
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  refine ((h1.add (h0.mul_left (U : ℝ))).mul_left (R ^ U)).congr fun j => ?_
  change R ^ U * ((j : ℝ) * (R ^ j / (j.factorial : ℝ)) + (U : ℝ) *
    (R ^ j / (j.factorial : ℝ))) = ((j + U : ℕ) : ℝ) * poisBound R U (j + U)
  simp only [poisBound, Nat.add_sub_cancel, Nat.cast_add, pow_add]
  ring

private lemma transition_term_bound {R rate : ℝ} (hR : 1 ≤ R) (hrate : 0 ≤ rate) (hrateR : rate ≤ R)
    {b U : ℕ} (hb : b ≤ U) (d k : ℕ) :
    let p := if b - k ≤ d then Model.poisPMF rate (d - (b - k)) else 0
    0 ≤ p ∧ p ≤ poisBound R U d := by
  dsimp only
  split_ifs with hk
  · unfold Model.poisPMF poisBound
    have hp : 0 ≤ rate ^ (d - (b - k)) := pow_nonneg hrate _
    have hexp : Real.exp (-rate) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le hp) (Nat.cast_nonneg _), ?_⟩
    calc _ ≤ R ^ d / ((d - (b - k)).factorial : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            calc Real.exp (-rate) * rate ^ (d - (b - k)) ≤ 1 * rate ^ (d - (b - k)) :=
                   mul_le_mul_of_nonneg_right hexp hp
              _ = rate ^ (d - (b - k)) := one_mul _
              _ ≤ R ^ (d - (b - k)) := pow_le_pow_left₀ hrate hrateR _
              _ ≤ R ^ d := pow_le_pow_right₀ hR (Nat.sub_le ..)
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg (by linarith : 0 ≤ R) _)
        (by positivity) (by exact_mod_cast Nat.factorial_le (show d - U ≤ d - (b - k) by omega))
  · exact ⟨le_rfl, poisBound_nonneg hR U d⟩

private lemma demand_sum (e : Fin ê) : ∑' k, (M.D e k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), PMF.tsum_coe, ENNReal.toReal_one]

private lemma demand_summable (e : Fin ê) : Summable fun k => (M.D e k).toReal :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

private lemma transProb_bounds (e : Fin ê) {R rate : ℝ} (hR : 1 ≤ R) (hrate : 0 ≤ rate) (hrateR : rate ≤ R)
    {b U : ℕ} (hb : b ≤ U) (d : ℕ) :
    0 ≤ M.transProb e rate b d ∧ M.transProb e rate b d ≤ poisBound R U d := by
  unfold Model.transProb
  let g := fun k : ℕ => poisBound R U d * (M.D e k).toReal
  have hg : Summable g := (demand_summable M e).mul_left _
  have h0 := fun k => mul_nonneg (ENNReal.toReal_nonneg (a := M.D e k))
    (transition_term_bound hR hrate hrateR hb d k).1
  have hle : ∀ k, (M.D e k).toReal *
      (if b - k ≤ d then Model.poisPMF rate (d - (b - k)) else 0) ≤ g k := by
    intro k
    rw [show g k = (M.D e k).toReal * poisBound R U d by exact mul_comm ..]
    exact mul_le_mul_of_nonneg_left (transition_term_bound hR hrate hrateR hb d k).2 ENNReal.toReal_nonneg
  refine ⟨tsum_nonneg h0, ?_⟩
  have ht := (Summable.of_nonneg_of_le h0 hle hg).tsum_le_tsum hle hg
  simpa [g, tsum_mul_left, demand_sum] using ht

private lemma transProb_cont (hM : M.Standing) (e : Fin ê) (b d : ℕ) :
    Continuous fun v : Feasible M => M.transProb e (M.lam (action M v) e) b d := by
  obtain ⟨R, hR, hbound⟩ := exists_lam_bound M hM e
  unfold Model.transProb
  refine continuous_tsum (u := fun k => poisBound R b d * (M.D e k).toReal) ?_
    ((demand_summable M e).mul_left _) ?_
  · intro k
    refine continuous_const.mul ?_
    by_cases hk : b - k ≤ d
    · simp only [if_pos hk, Model.poisPMF]
      exact (((lam_cont M e).neg.rexp).mul ((lam_cont M e).pow _)).div_const _
    · simp only [if_neg hk]
      exact continuous_const
  · intro k v
    obtain ⟨h0, hle⟩ := transition_term_bound hR (lam_nonneg M hM v e) (hbound v) le_rfl d k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg h0), mul_comm]
    exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg

private lemma mixProb_cont (hM : M.Standing) (e : Fin ê) (d : ℕ) :
    Continuous fun v : Feasible M => M.mixProb (action M v) e d :=
  continuous_finsetSum _ fun b _ => (action_d_cont M e b).mul (transProb_cont M hM e b d)

private lemma next_d_cont (hM : M.Standing) (e : Fin ê) (d : ℕ) :
    Continuous fun v : Feasible M => (M.next (action M v)).d e d := by
  by_cases hd : d ≤ M.U e
  · simpa [Model.next, hd] using mixProb_cont M hM e d
  · simpa [Model.next, hd] using (continuous_const (y := (0 : ℝ)) : Continuous fun _ : Feasible M => (0 : ℝ))

private lemma next_r_cont (e : Fin ê) : Continuous fun v : Feasible M => (M.next (action M v)).r e :=
  (action_r_cont M e).add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_finsetSum _ fun b _ => (action_d_cont M i b).mul continuous_const)))

private lemma weighted_mix_cont (hM : M.Standing) (e : Fin ê) (w : ℕ → ℝ)
    (hw₀ : ∀ d, 0 ≤ w d) (hw₁ : ∀ d, w d ≤ d) :
    Continuous fun v : Feasible M => ∑' d, w d * M.mixProb (action M v) e d := by
  obtain ⟨R, hR, hbound⟩ := exists_lam_bound M hM e
  refine continuous_tsum (u := fun d : ℕ => (d : ℝ) * poisBound R (M.U e) d)
    (fun d => continuous_const.mul (mixProb_cont M hM e d)) (poisBound_summable R _) ?_
  intro d v
  have hprob := fun b (hb : b ∈ Icc (M.L e) (M.U e)) =>
    transProb_bounds M e hR (lam_nonneg M hM v e) (hbound v) (Finset.mem_Icc.mp hb).2 d
  have h0 : 0 ≤ M.mixProb (action M v) e d :=
    Finset.sum_nonneg fun b hb => mul_nonneg (v.2.nonneg e b) (hprob b hb).1
  have h1 : M.mixProb (action M v) e d ≤ poisBound R (M.U e) d := calc
    _ ≤ ∑ b ∈ Icc (M.L e) (M.U e), (action M v).d e b * poisBound R (M.U e) d :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hprob b hb).2 (v.2.nonneg e b)
    _ = (↑(M.nst e) / M.n) * poisBound R (M.U e) d := by
      rw [← Finset.sum_mul, action, v.2.mass e]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (nst_div_n_le_one M hM e) (poisBound_nonneg hR _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw₀ d) h0)]
  exact mul_le_mul (hw₁ d) h1 h0 (Nat.cast_nonneg _)

private lemma next_s_cont (hM : M.Standing) (e : Fin ê) :
    Continuous fun v : Feasible M => (M.next (action M v)).s e := by
  simpa [Model.next, ite_mul] using
    weighted_mix_cont M hM e (fun d => if M.U e < d then (d : ℝ) else 0)
      (fun d => by split_ifs <;> positivity) (fun d => by split_ifs <;> simp)

private lemma next_u_cont (hM : M.Standing) (e : Fin ê) :
    Continuous fun v : Feasible M => (M.next (action M v)).u e := by
  simpa [Model.next, ite_mul] using
    weighted_mix_cont M hM e (fun d => if M.U e < d then (d : ℝ) - (M.U e : ℝ) else 0)
      (fun d => by
        split_ifs with h
        · exact sub_nonneg.mpr (by exact_mod_cast h.le)
        · rfl)
      (fun d => by
        split_ifs
        · exact sub_le_self _ (Nat.cast_nonneg _)
        · positivity)

end Transition

section OptimalActions

variable {ê : ℕ} (M : Model ê)

private lemma c2_cont {B : Type*} [TopologicalSpace B] (hM : M.Standing)
    (x : B → State ê) (a : B → Action ê)
    (hxd : ∀ e d, Continuous fun v => (x v).d e d)
    (hxr : ∀ e, Continuous fun v => (x v).r e)
    (hxs : ∀ e, Continuous fun v => (x v).s e)
    (hxu : ∀ e, Continuous fun v => (x v).u e)
    (had : ∀ e d, Continuous fun v => (a v).d e d)
    (har : ∀ e, Continuous fun v => (a v).r e) :
    Continuous fun v => M.c2 (x v) (a v) := by
  have hflow : Continuous fun v => M.flowSupply (x v) (a v) := by
    apply continuous_pi
    intro k
    cases k with
    | inl e => exact (hxs e).add (continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((hxd e b).sub (had e b)))
    | inr e => exact (hxr e).sub (har e)
  have hvalue : Continuous fun v => M.flowValue (x v) (a v) :=
    (transshipValue_continuous _ (flowCoeff_nonneg M hM) _ extNode_injective 0 extNode_ne_zero).comp hflow
  unfold Model.c2
  exact ((continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_const.mul (hxu e))).add
    (continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_const.mul
      (continuous_finsetSum _ fun b _ => (continuous_finsetSum _ fun d _ =>
        (hxd e d).sub (had e d)).abs)))).add (continuous_const.mul hvalue)

private noncomputable def firstCost (x : State ê) (v : Feasible M) : ℝ :=
  M.c2 x (action M v) + M.Nhat (action M v)

private noncomputable def stageCost (p : Feasible M × Feasible M) : ℝ :=
  firstCost M (M.next (action M p.1)) p.2

private lemma firstCost_cont (hM : M.Standing) (x : State ê) : Continuous (firstCost M x) :=
  (c2_cont M hM (fun _ => x) (action M) (fun _ _ => continuous_const)
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => continuous_const)
    (action_d_cont M) (action_r_cont M)).add
    ((continuous_Nhat M).comp continuous_subtype_val)

private lemma stageCost_cont (hM : M.Standing) : Continuous (stageCost M) := by
  have hc : Continuous fun v : Feasible M × Feasible M =>
      M.c2 (M.next (action M v.1)) (action M v.2) :=
    c2_cont M hM (fun v : Feasible M × Feasible M => M.next (action M v.1)) (fun v => action M v.2)
      (fun e d => (next_d_cont M hM e d).comp continuous_fst)
      (fun e => (next_r_cont M e).comp continuous_fst)
      (fun e => (next_s_cont M hM e).comp continuous_fst)
      (fun e => (next_u_cont M hM e).comp continuous_fst)
      (fun e d => (action_d_cont M e d).comp continuous_snd)
      (fun e => (action_r_cont M e).comp continuous_snd)
  have hn : Continuous fun v : Feasible M × Feasible M => M.Nhat (action M v.2) :=
    ((continuous_Nhat M).comp (continuous_subtype_val : Continuous (Subtype.val : Feasible M → ActVec M))).comp
      continuous_snd
  exact hc.add hn

private noncomputable def tailCost (s : ℕ → Feasible M) : ℝ :=
  ∑' k : ℕ, M.γ ^ (k + 1) * stageCost M (s k, s (k + 1))

private lemma tail_majorant (hM : M.Standing) : ∃ C : ℝ,
    (Summable fun k : ℕ => M.γ ^ (k + 1) * C) ∧ ∀ k (s : ℕ → Feasible M),
      ‖M.γ ^ (k + 1) * stageCost M (s k, s (k + 1))‖ ≤ M.γ ^ (k + 1) * C := by
  let : CompactSpace (Feasible M) := isCompact_iff_compactSpace.mp (actSet_isCompact M hM)
  obtain ⟨C, hC⟩ := (isCompact_range (stageCost_cont M hM).norm).bddAbove
  have hs := summable_geometric_of_lt_one hM.gamma_nonneg hM.gamma_lt_one
  refine ⟨C, (summable_nat_add_iff 1).2 (hs.mul_right C), fun k s => ?_⟩
  rw [norm_mul, Real.norm_eq_abs (M.γ ^ (k + 1)), abs_of_nonneg (pow_nonneg hM.gamma_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self (s k, s (k + 1)))) (pow_nonneg hM.gamma_nonneg _)

private lemma tailCost_cont (hM : M.Standing) : Continuous (tailCost M) := by
  obtain ⟨C, hs, hb⟩ := tail_majorant M hM
  exact continuous_tsum (fun k => continuous_const.mul ((stageCost_cont M hM).comp
    ((continuous_apply k).prodMk (continuous_apply (k + 1))))) hs hb

private lemma J_eq_first_add_tail (hM : M.Standing) (x : State ê) (s : ℕ → Feasible M) :
    M.J x (fun k => action M (s k)) = firstCost M x (s 0) + tailCost M s := by
  obtain ⟨C, hs, hb⟩ := tail_majorant M hM
  let f := fun k : ℕ => M.γ ^ k *
    (M.c2 (M.traj x (fun j => action M (s j)) k) (action M (s k)) + M.Nhat (action M (s k)))
  have hf : Summable f := (summable_nat_add_iff 1).mp (hs.of_norm_bounded (fun k => hb k s))
  change ∑' k, f k = _
  rw [hf.tsum_eq_zero_add]
  simp only [f, pow_zero, one_mul]
  rfl

private lemma Vhat_eq_range (hM : M.Standing) (x : State ê) :
    M.Vhat x = sInf (Set.range fun s : ℕ → Feasible M => firstCost M x (s 0) + tailCost M s) := by
  change sInf (Set.range (fun a : {a : ℕ → Action ê // ∀ k, M.InA (a k)} => M.J x a.1)) = _
  congr 1
  ext v
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    let s : ℕ → Feasible M := fun k => ⟨ofAction M (a k), ofAction_mem_actSet M (ha k)⟩
    refine ⟨s, ?_⟩
    change firstCost M x (s 0) + tailCost M s = M.J x a
    rw [← J_eq_first_add_tail M hM]
    congr 1
    funext k
    exact toAction_ofAction M (ha k)
  · rintro ⟨s, rfl⟩
    exact ⟨⟨fun k => action M (s k), fun k => (s k).2⟩, J_eq_first_add_tail M hM x s⟩

private lemma Vhat_next_cont (hM : M.Standing) :
    Continuous fun v : Feasible M => M.Vhat (M.next (action M v)) := by
  let : CompactSpace (Feasible M) := isCompact_iff_compactSpace.mp (actSet_isCompact M hM)
  have hcont : Continuous fun p : Feasible M × (ℕ → Feasible M) =>
      stageCost M (p.1, p.2 0) + tailCost M p.2 :=
    ((stageCost_cont M hM).comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).add
      ((tailCost_cont M hM).comp continuous_snd)
  simpa only [Vhat_eq_range M hM, ← Set.image_univ, stageCost] using
    (isCompact_univ : IsCompact (Set.univ : Set (ℕ → Feasible M))).continuous_sInf hcont

private lemma exists_optimal_action (hM : M.Standing) (x : State ê) : ∃ a, M.IsOptimalAction x a := by
  let : CompactSpace (Feasible M) := isCompact_iff_compactSpace.mp (actSet_isCompact M hM)
  obtain ⟨v, hv⟩ := actSet_nonempty M hM
  let : Nonempty (Feasible M) := ⟨⟨v, hv⟩⟩
  have hcont : Continuous fun v : Feasible M => firstCost M x v + M.γ * M.Vhat (M.next (action M v)) :=
    (firstCost_cont M hM x).add (continuous_const.mul (Vhat_next_cont M hM))
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨action M u, u.2, fun a ha => ?_⟩
  let w : Feasible M := ⟨ofAction M a, ofAction_mem_actSet M ha⟩
  have h := hu (show w ∈ Set.univ from trivial)
  change firstCost M x u + M.γ * M.Vhat (M.next (action M u)) ≤
    firstCost M x w + M.γ * M.Vhat (M.next (action M w)) at h
  have hw : action M w = a := toAction_ofAction M ha
  simpa only [firstCost, hw] using h

end OptimalActions

private lemma c2_self {ê : ℕ} (M : Model ê) (hM : M.Standing) (a : Action ê) :
    M.c2 (toState a) a = 0 := by
  have hflow : M.flowSupply (toState a) a = 0 := by
    funext k
    cases k <;> simp [Model.flowSupply, toState]
  have hzero : transshipValue M.flowCoeff Model.extNode (0 : Fin ê ⊕ Fin ê → ℝ) = 0 := by
    apply le_antisymm _ (transshipValue_nonneg _ (flowCoeff_nonneg M hM) _ _)
    simpa [transshipCost] using transshipValue_le _ (flowCoeff_nonneg M hM) _ _ _
      (feasible_zero (Model.extNode (ê := ê)))
  unfold Model.c2 Model.flowValue
  rw [hflow, hzero]
  simp [toState]

end Micromobility.Transient

open Micromobility.Transient in
/-- An optimal action can be chosen again when its own inventory is the current state. -/
theorem solution {ê : ℕ} (M : Model ê) (hM : M.Standing) (htri : M.TriangleIneq)
    (x : State ê) (hx : M.InX x) :
    ∃ π : State ê → Action ê, M.IsOptimalPolicy π ∧ π (toState (π x)) = π x := by
  classical
  obtain ⟨a, ha⟩ := exists_optimal_action M hM x
  have hstay : M.IsOptimalAction (toState a) a := by
    refine ⟨ha.1, fun b hb => ?_⟩
    have h := ha.2 b hb
    have ht := htri x hx b a hb ha.1
    rw [c2_self M hM a]
    linarith
  let pick : State ê → Action ê := fun y => Classical.choose (exists_optimal_action M hM y)
  let π : State ê → Action ê := fun y => if y = x ∨ y = toState a then a else pick y
  refine ⟨π, ?_, ?_⟩
  · intro y _
    dsimp only [π]
    split_ifs with hy
    · rcases hy with rfl | rfl
      · exact ha
      · exact hstay
    · exact Classical.choose_spec (exists_optimal_action M hM y)
  · simp [π]
