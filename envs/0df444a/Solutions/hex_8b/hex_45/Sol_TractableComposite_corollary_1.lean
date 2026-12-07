-- Prove2me | solution 1 for TractableComposite.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T23:22:08.726598+00:00
-- url     : https://prove2.me/submissions/eadcc446-f691-4451-b9d5-b3eddc14a0b4

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Supermodularity_Monotonicity_SupermodularOn
import Definitions.hex_3d.hex_f7.Def_TractableComposite_ip
import Definitions.hex_0b.hex_a5.Def_TractableComposite_phiBar
import Definitions.hex_6e.hex_17.Def_TractableComposite_vtx
import Definitions.hex_bd.hex_6c.Def_TractableComposite_Q
import Definitions.hex_47.hex_21.Def_TractableComposite_vertQ
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_fb.hex_10.Def_TractableComposite_ConcaveExtendable
import Definitions.hex_f8.hex_ee.Def_TractableComposite_IsTightFacet
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_e8.hex_d2.Def_TractableComposite_gridPt
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_4c.hex_31.Def_TractableComposite_stairSimplex
import Definitions.hex_a1.hex_e6.Def_TractableComposite_Zmap
import Definitions.hex_73.hex_52.Def_TractableComposite_theta
import Definitions.hex_18.hex_56.Def_TractableComposite_alphaPi
import Definitions.hex_e7.hex_fa.Def_TractableComposite_bPi
import Definitions.hex_00.hex_1e.Def_TractableComposite_alg1Prog
import Theorems.hex_30.hex_84.Thm_TractableComposite_proposition_4
import Theorems.hex_11.hex_de.Thm_TractableComposite_eq_15_interpolation
import Theorems.hex_dd.hex_25.Thm_TractableComposite_sorted_staircase_combination

open TractableComposite

namespace Cor1Helpers

/-! ## Section 1: `StateM ℕ` execution primitives -/

private lemma sm_bind {α β : Type} (m : StateM ℕ α) (f : α → StateM ℕ β) (t : ℕ) :
    (m >>= f).run t = (f (m.run t).1).run (m.run t).2 := rfl

private lemma sm_pure {α : Type} (x : α) (t : ℕ) :
    (pure x : StateM ℕ α).run t = (x, t) := rfl

private lemma sm_forIn_nil {α β : Type} (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (t : ℕ) :
    (forIn ([] : List α) b f).run t = (b, t) := rfl

private lemma sm_forIn_cons {α β : Type} (x : α) (xs : List α) (b : β)
    (f : α → β → StateM ℕ (ForInStep β)) (t : ℕ) :
    (forIn (x :: xs) b f).run t =
      match (f x b).run t with
      | (ForInStep.done b', t') => (b', t')
      | (ForInStep.yield b', t') => (forIn xs b' f).run t' := by
  rw [List.forIn_cons, sm_bind]
  cases (f x b).run t with
  | mk step t' => cases step <;> rfl

private lemma sm_tick (k t : ℕ) : (LNTopology.Hermetization.tick k).run t = ((), t + k) := rfl
private lemma sm_rsub (x y : ℝ) (t : ℕ) : (rsub x y).run t = (x - y, t + 1) := rfl
private lemma sm_radd (x y : ℝ) (t : ℕ) : (radd x y).run t = (x + y, t + 1) := rfl
private lemma sm_rmul (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rmul x y).run t = (x * y, t + 1) := rfl
private lemma sm_rdiv (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rdiv x y).run t = (x / y, t + 1) := rfl
private lemma sm_rle (x y : ℝ) (t : ℕ) :
    (LNTopology.Hermetization.rle x y).run t = (decide (x ≤ y), t + 1) := rfl
private lemma sm_phiAt {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (t : ℕ) :
    (phiAt φ x).run t = (φ x, t + 1) := rfl

/-! ## Section 2: `mergeTwo` and `mergeRange` specification & complexity -/

private def leKey {d n : ℕ} (z : Fin d → Fin (n + 1) → ℝ)
    (p q : Fin d × Fin (n + 1)) : Prop :=
  z q.1 q.2 < z p.1 p.2 ∨
    (z q.1 q.2 = z p.1 p.2 ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private lemma leKey_z_ge {d n : ℕ} {z : Fin d → Fin (n + 1) → ℝ}
    {p q : Fin d × Fin (n + 1)} (h : leKey z p q) :
    z q.1 q.2 ≤ z p.1 p.2 := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

private lemma mergeTwo_spec {d n : ℕ} (z : Fin d → Fin (n + 1) → ℝ)
    (xs ys : List (Fin d × Fin (n + 1)))
    (hxs : xs.Pairwise (leKey z)) (hys : ys.Pairwise (leKey z))
    (hrow : ∀ x ∈ xs, ∀ y ∈ ys, x.1 < y.1) (t : ℕ) :
    let res := (mergeTwo z xs ys).run t
    res.2 ≤ t + xs.length + ys.length + 1 ∧
    res.1.Perm (xs ++ ys) ∧
    res.1.Pairwise (leKey z) := by
  induction hlen : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys t with
  | h m ih =>
    cases xs with
    | nil =>
      simp only [mergeTwo, sm_bind, sm_tick, sm_pure, List.length_nil, List.nil_append]
      exact ⟨by omega, List.Perm.refl _, hys⟩
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [mergeTwo, sm_bind, sm_tick, sm_pure, List.length_nil, List.append_nil]
        exact ⟨by omega, List.Perm.refl _, hxs⟩
      | cons y ys' =>
        simp only [mergeTwo, sm_bind, sm_rle]
        by_cases hcmp : z y.1 y.2 ≤ z x.1 x.2
        · simp only [decide_eq_true hcmp, ↓reduceIte, sm_bind, sm_pure]
          have hxs_pw := List.pairwise_cons.mp hxs
          have hrow' : ∀ a ∈ xs', ∀ b ∈ y :: ys', a.1 < b.1 :=
            fun a ha b hb => hrow a (List.mem_cons_of_mem x ha) b hb
          have hsub := ih (xs'.length + (y :: ys').length) (by simp at hlen ⊢; omega)
            xs' (y :: ys') hxs_pw.2 hys hrow' (t + 1) rfl
          rcases hsub with ⟨ht, hperm, hpw⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_cons] at ht ⊢; omega
          · exact hperm.cons x
          · rw [List.pairwise_cons]
            refine ⟨?_, hpw⟩
            intro q hq
            have hq' := hperm.mem_iff.mp hq
            rw [List.mem_append] at hq'
            rcases hq' with hq_xs | hq_y
            · exact hxs_pw.1 q hq_xs
            · have hxy_row : x.1 < q.1 := hrow x (List.mem_cons_self ..) q hq_y
              have hzq : z q.1 q.2 ≤ z x.1 x.2 := by
                rcases List.mem_cons.mp hq_y with rfl | hq_ys
                · exact hcmp
                · exact (leKey_z_ge ((List.pairwise_cons.mp hys).1 q hq_ys)).trans hcmp
              rcases lt_or_eq_of_le hzq with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, Or.inl hxy_row⟩
        · have hlt_xy : z x.1 x.2 < z y.1 y.2 := lt_of_not_ge hcmp
          simp only [decide_eq_false hcmp, Bool.false_eq_true, ↓reduceIte, sm_bind, sm_pure]
          have hys_pw := List.pairwise_cons.mp hys
          have hrow' : ∀ a ∈ x :: xs', ∀ b ∈ ys', a.1 < b.1 :=
            fun a ha b hb => hrow a ha b (List.mem_cons_of_mem y hb)
          have hsub := ih ((x :: xs').length + ys'.length) (by simp at hlen ⊢; omega)
            (x :: xs') ys' hxs hys_pw.2 hrow' (t + 1) rfl
          rcases hsub with ⟨ht, hperm, hpw⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.length_cons] at ht ⊢; omega
          · exact (hperm.cons y).trans (List.perm_middle.symm)
          · rw [List.pairwise_cons]
            refine ⟨?_, hpw⟩
            intro q hq
            have hq' := hperm.mem_iff.mp hq
            rw [List.mem_append] at hq'
            rcases hq' with hq_x | hq_ys
            · rcases List.mem_cons.mp hq_x with rfl | hq_xs
              · exact Or.inl hlt_xy
              · exact Or.inl ((leKey_z_ge ((List.pairwise_cons.mp hxs).1 q hq_xs)).trans_lt hlt_xy)
            · exact hys_pw.1 q hq_ys

private lemma row_loop_spec {d n : ℕ} (i : Fin d) (xs : List ℕ)
    (acc : List (Fin d × Fin (n + 1))) (t : ℕ) :
    (forIn xs acc (fun (jj : ℕ) (r : List (Fin d × Fin (n + 1))) => do
        LNTopology.Hermetization.tick 1
        pure (ForInStep.yield ((i, ⟨n - jj, by omega⟩) :: r)))).run t =
      (xs.reverse.map (fun jj => (i, ⟨n - jj, by omega⟩)) ++ acc, t + xs.length) := by
  induction xs generalizing acc t with
  | nil => rfl
  | cons x xs ih =>
    rw [sm_forIn_cons]
    simp only [sm_bind, sm_tick, sm_pure]
    rw [ih]
    refine Prod.ext ?_ (by simp only [List.length_cons]; omega)
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]

private lemma clog_half_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 (len - len / 2) ≤ Nat.clog 2 len - 1 := by
  have hk_pos : 1 ≤ Nat.clog 2 len := by
    have : 0 < Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
    omega
  have hpow : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have h2 : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ, mul_comm]
  have hceil : len - len / 2 ≤ 2 ^ (Nat.clog 2 len - 1) := by omega
  exact (Nat.clog_le_iff_le_pow (by omega)).mpr hceil

private lemma mergeRange_spec {d n : ℕ} (hn : 1 ≤ n)
    (z : Fin d → Fin (n + 1) → ℝ)
    (hz : ∀ i (j₁ j₂ : Fin (n + 1)), 1 ≤ j₁.val → j₁ ≤ j₂ → z i j₂ ≤ z i j₁) :
    ∀ len, 1 ≤ len → ∀ lo, lo + len ≤ d → ∀ t,
      let res := (mergeRange z lo len).run t
      res.2 ≤ t + 2 * len * n * (Nat.clog 2 len + 1) ∧
      res.1.length = len * n ∧
      res.1.Nodup ∧
      (∀ p : Fin d × Fin (n + 1), p ∈ res.1 ↔ lo ≤ p.1.val ∧ p.1.val < lo + len ∧ 1 ≤ p.2.val) ∧
      res.1.Pairwise (leKey z) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro hlen lo hbound t
    unfold mergeRange
    by_cases hle1 : len ≤ 1
    · have hlen1 : len = 1 := by omega
      subst hlen1
      have hlo : lo < d := by omega
      simp only [le_refl, ↓reduceDIte, sm_bind, sm_tick, and_true, dif_pos hlo, sm_pure]
      have hloop := row_loop_spec (d := d) (n := n) ⟨lo, hlo⟩ (List.range n) [] (t + 1)
      rw [hloop]
      simp only [List.append_nil, List.length_range]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have : Nat.clog 2 1 = 0 := Nat.clog_one_right 2
        rw [this]; nlinarith
      · simp
      · rw [List.nodup_map_iff_inj_on (List.nodup_reverse.mpr List.nodup_range)]
        intro a ha b hb hab
        rw [List.mem_reverse, List.mem_range] at ha hb
        have := congrArg (fun p : Fin d × Fin (n + 1) => p.2.val) hab
        simp at this; omega
      · intro p
        simp only [List.mem_map, List.mem_reverse, List.mem_range]
        constructor
        · rintro ⟨jj, hjj, rfl⟩
          exact ⟨le_refl _, by simp, by simp; omega⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨n - p.2.val, by omega, ?_⟩
          ext
          · simp; omega
          · simp; omega
      · rw [List.pairwise_map]
        have hpw_rev : (List.range n).reverse.Pairwise (· > ·) :=
          List.pairwise_reverse.mpr List.pairwise_lt_range
        apply List.Pairwise.imp_of_mem _ hpw_rev
        intro a b ha hb hab
        rw [List.mem_reverse, List.mem_range] at ha hb
        have hlt_col : (⟨n - a, by omega⟩ : Fin (n + 1)) < ⟨n - b, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have hle : z ⟨lo, hlo⟩ ⟨n - b, by omega⟩ ≤ z ⟨lo, hlo⟩ ⟨n - a, by omega⟩ :=
          hz ⟨lo, hlo⟩ ⟨n - a, by omega⟩ ⟨n - b, by omega⟩ (by simp; omega) hlt_col.le
        rcases lt_or_eq_of_le hle with hlt | heq'
        · exact Or.inl hlt
        · exact Or.inr ⟨heq', Or.inr ⟨rfl, hlt_col⟩⟩
    · have hlen2 : 2 ≤ len := by omega
      simp only [dif_neg hle1, sm_bind]
      set len₁ := len / 2
      set len₂ := len - len / 2
      have hlen1_pos : 1 ≤ len₁ := by omega
      have hlen2_pos : 1 ≤ len₂ := by omega
      have hlen1_lt : len₁ < len := by omega
      have hlen2_lt : len₂ < len := by omega
      have h1 := ih len₁ hlen1_lt hlen1_pos lo (by omega) t
      set res₁ := (mergeRange z lo len₁).run t
      have h2 := ih len₂ hlen2_lt hlen2_pos (lo + len₁) (by omega) res₁.2
      set res₂ := (mergeRange z (lo + len₁) len₂).run res₁.2
      have hrow : ∀ x ∈ res₁.1, ∀ y ∈ res₂.1, x.1 < y.1 := by
        intro x hx y hy
        have hx' := (h1.2.2.2.1 x).mp hx
        have hy' := (h2.2.2.2.1 y).mp hy
        exact Fin.lt_def.mpr (by omega)
      have hm := mergeTwo_spec z res₁.1 res₂.1 h1.2.2.2.2 h2.2.2.2.2 hrow res₂.2
      rcases hm with ⟨ht_m, hperm_m, hpw_m⟩
      refine ⟨?_, ?_, ?_, ?_, hpw_m⟩
      · have hclog1 : Nat.clog 2 len₁ ≤ Nat.clog 2 len - 1 :=
          (Nat.clog_mono_right 2 (by omega : len₁ ≤ len₂)).trans (clog_half_le hlen2)
        have hclog2 : Nat.clog 2 len₂ ≤ Nat.clog 2 len - 1 := clog_half_le hlen2
        have hk_pos : 1 ≤ Nat.clog 2 len := by
          have : 0 < Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
          omega
        have ht1 : res₁.2 ≤ t + 2 * len₁ * n * Nat.clog 2 len := by
          have hle_c : Nat.clog 2 len₁ + 1 ≤ Nat.clog 2 len := by omega
          calc res₁.2 ≤ t + 2 * len₁ * n * (Nat.clog 2 len₁ + 1) := h1.1
            _ ≤ t + 2 * len₁ * n * Nat.clog 2 len := by gcongr
        have ht2 : res₂.2 ≤ res₁.2 + 2 * len₂ * n * Nat.clog 2 len := by
          have hle_c : Nat.clog 2 len₂ + 1 ≤ Nat.clog 2 len := by omega
          calc res₂.2 ≤ res₁.2 + 2 * len₂ * n * (Nat.clog 2 len₂ + 1) := h2.1
            _ ≤ res₁.2 + 2 * len₂ * n * Nat.clog 2 len := by gcongr
        have hsum_len : len₁ + len₂ = len := by omega
        have h1_le_ln : 1 ≤ len * n := by nlinarith
        calc ((mergeTwo z res₁.1 res₂.1).run res₂.2).2
            ≤ res₂.2 + res₁.1.length + res₂.1.length + 1 := ht_m
          _ = res₂.2 + len₁ * n + len₂ * n + 1 := by rw [h1.2.1, h2.2.1]
          _ ≤ (t + 2 * len₁ * n * Nat.clog 2 len) + 2 * len₂ * n * Nat.clog 2 len +
                len₁ * n + len₂ * n + 1 := by omega
          _ = t + 2 * (len₁ + len₂) * n * Nat.clog 2 len + (len₁ + len₂) * n + 1 := by ring
          _ = t + 2 * len * n * Nat.clog 2 len + len * n + 1 := by rw [hsum_len]
          _ ≤ t + 2 * len * n * Nat.clog 2 len + 2 * len * n := by linarith
          _ = t + 2 * len * n * (Nat.clog 2 len + 1) := by ring
      · rw [hperm_m.length_eq, List.length_append, h1.2.1, h2.2.1]
        have : len₁ + len₂ = len := by omega
        nlinarith
      · rw [hperm_m.nodup_iff, List.nodup_append]
        refine ⟨h1.2.2.1, h2.2.2.1, ?_⟩
        intro a ha b hb hab
        subst hab
        exact (hrow a ha a hb).ne rfl
      · intro p
        rw [hperm_m.mem_iff, List.mem_append, h1.2.2.2.1 p, h2.2.2.2.1 p]
        dsimp only [len₁, len₂]
        omega

/-! ## Section 3: Convex hull & `Zmap` properties on `Q a` -/

private lemma mem_convexHull_range_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {v : Fin m → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Fin m → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ x = ∑ k, w k • v k := by
  classical
  rw [convexHull_eq] at hx
  obtain ⟨ι, t, w', z', hw', hsum', hz', hcm⟩ := hx
  let f : ι → Fin m := fun idx =>
    if h : idx ∈ t then Classical.choose (hz' idx h) else ⟨0, by omega⟩
  let W : Fin m → ℝ := fun k => ∑ idx ∈ t.filter (fun idx => f idx = k), w' idx
  refine ⟨W, ?_, ?_, ?_⟩
  · intro k
    exact Finset.sum_nonneg fun idx hidx => hw' idx (Finset.mem_filter.mp hidx).1
  · dsimp [W]
    rw [Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    exact hsum'
  · rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hsum']
    have hterm : ∀ idx ∈ t, w' idx • z' idx = w' idx • v (f idx) := by
      intro idx hidx
      congr 1
      dsimp [f]
      rw [dif_pos hidx]
      exact (Classical.choose_spec (hz' idx hidx)).symm
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [W]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro idx hidx
    rw [(Finset.mem_filter.mp hidx).2]

private lemma q_row_convex_comb {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ Q a) (i : Fin d) :
    ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      s i = ∑ k, w k • vtx a i k :=
  mem_convexHull_range_fin (Nat.succ_pos n) (hs i)

private lemma q_col_zero {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ Q a) (i : Fin d) :
    s i 0 = a i 0 := by
  obtain ⟨w, _, hw1, hsi⟩ := q_row_convex_comb hs i
  have := congrFun hsi 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vtx, min_eq_left (Fin.zero_le _)] at this
  rw [this, ← Finset.sum_mul, hw1, one_mul]

private lemma zmap_eq_tail_sum {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    (ha : ∀ i, StrictMono (a i)) {s : Fin d → Fin (n + 1) → ℝ} (i : Fin d)
    {w : Fin (n + 1) → ℝ} (hsi : s i = ∑ k, w k • vtx a i k)
    {j : Fin (n + 1)} (hj : 1 ≤ j.val) :
    Zmap a s i j = ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), w k := by
  have hj0 : j.val ≠ 0 := by omega
  unfold Zmap
  rw [dif_neg hj0]
  set jm : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  have hlt : jm < j := Fin.mk_lt_mk.mpr (by omega)
  have hden : a i j - a i jm ≠ 0 := (sub_pos.mpr (ha i hlt)).ne'
  have hdiff : s i j - s i jm =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), w k) * (a i j - a i jm) := by
    rw [hsi]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hjk : j ≤ k
    · have hjmk : jm ≤ k := le_trans hlt.le hjk
      simp only [if_pos hjk, vtx, min_eq_left hjk, min_eq_left hjmk]
      ring
    · have hkjm : k ≤ jm := Fin.mk_le_mk.mpr (by
        have : k.val < j.val := not_le.mp hjk
        omega)
      have hkj : k ≤ j := le_trans hkjm hlt.le
      simp only [if_neg hjk, vtx, min_eq_right hkj, min_eq_right hkjm]
      ring
  rw [hdiff, mul_div_cancel_right₀ _ hden]

private lemma zmap_antitone_on_Q {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    (ha : ∀ i, StrictMono (a i)) {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ Q a) :
    ∀ i (j₁ j₂ : Fin (n + 1)), 1 ≤ j₁.val → j₁ ≤ j₂ → Zmap a s i j₂ ≤ Zmap a s i j₁ := by
  intro i j₁ j₂ hj₁ hle
  obtain ⟨w, hw0, _, hsi⟩ := q_row_convex_comb hs i
  have hj₂ : 1 ≤ j₂.val := le_trans hj₁ hle
  rw [zmap_eq_tail_sum ha i hsi hj₁, zmap_eq_tail_sum ha i hsi hj₂]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_trans hle hk
  · intro k _ _
    exact hw0 k

/-! ## Section 4: `alg1Prog` exact output & tick bound -/

private lemma gridPt_card_le {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (k : ℕ) (i : Fin d) :
    (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card ≤ n := by
  calc (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card
      ≤ (Finset.univ.filter (fun t : Fin (d * n) => π t = i)).card :=
        Finset.card_le_card (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2)
    _ = n := hπ i

private lemma gridPt_val_eq {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (k : ℕ) (i : Fin d) :
    (gridPt π k i).val = (Finset.univ.filter (fun t : Fin (d * n) => t.val < k ∧ π t = i)).card :=
  Nat.min_eq_left (gridPt_card_le hπ k i)

private lemma gridPt_zero {d n : ℕ} (π : Fin (d * n) → Fin d) (i : Fin d) :
    gridPt π 0 i = 0 := by
  ext; simp [gridPt]

private lemma gridPt_last {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (i : Fin d) :
    gridPt π (d * n) i = Fin.last n := by
  ext
  rw [gridPt_val_eq hπ]
  have : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n ∧ π t = i) =
      Finset.univ.filter (fun t : Fin (d * n) => π t = i) := by
    ext t; simp
  rw [this, hπ i]; rfl

private lemma gridPt_mono {d n : ℕ} (π : Fin (d * n) → Fin d) (i : Fin d) :
    Monotone (fun k => gridPt π k i) := by
  intro k₁ k₂ hk
  change (gridPt π k₁ i).val ≤ (gridPt π k₂ i).val
  simp only [gridPt]
  apply min_le_min_right n
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hk, ht.2⟩

private lemma gridPt_succ_ne {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) {i : Fin d} (hi : i ≠ π t) :
    gridPt π (t.val + 1) i = gridPt π t.val i := by
  ext
  rw [gridPt_val_eq hπ, gridPt_val_eq hπ]
  congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, hpi⟩
    refine ⟨?_, hpi⟩
    by_contra hge
    have : s = t := Fin.ext (by omega)
    subst this; exact hi hpi.symm
  · rintro ⟨hs, hpi⟩
    exact ⟨by omega, hpi⟩

private lemma gridPt_succ_eq {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) :
    (gridPt π (t.val + 1) (π t)).val = (gridPt π t.val (π t)).val + 1 := by
  rw [gridPt_val_eq hπ, gridPt_val_eq hπ]
  have hset : Finset.univ.filter (fun s : Fin (d * n) => s.val < t.val + 1 ∧ π s = π t) =
      insert t (Finset.univ.filter (fun s : Fin (d * n) => s.val < t.val ∧ π s = π t)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hpi⟩
      by_cases hst : s = t
      · exact Or.inl hst
      · exact Or.inr ⟨by have : s.val ≠ t.val := fun h => hst (Fin.ext h); omega, hpi⟩
    · rintro (rfl | ⟨hs, hpi⟩)
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, hpi⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

private lemma gridPt_lt_n_of_step {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) : (gridPt π t.val (π t)).val < n := by
  have h1 := gridPt_succ_eq hπ t
  have h2 := (gridPt π (t.val + 1) (π t)).isLt
  omega

private lemma sInf_gridPt_eq {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    (t : Fin (d * n)) :
    sInf {k : ℕ | (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π k (π t)).val} = t.val + 1 := by
  have hmem : t.val + 1 ∈ {k : ℕ | (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π k (π t)).val} := by
    change (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π (t.val + 1) (π t)).val
    exact le_refl _
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨t.val + 1, hmem⟩
    intro k hk
    by_contra hlt
    have hle : k ≤ t.val := by omega
    have hm : (gridPt π k (π t)).val ≤ (gridPt π t.val (π t)).val := gridPt_mono π (π t) hle
    have hs := gridPt_succ_eq hπ t
    have hk' : (gridPt π (t.val + 1) (π t)).val ≤ (gridPt π k (π t)).val := hk
    omega

private lemma order_movement_props {d n : ℕ}
    {z : Fin d → Fin (n + 1) → ℝ}
    (hz : ∀ i (j₁ j₂ : Fin (n + 1)), 1 ≤ j₁.val → j₁ ≤ j₂ → z i j₂ ≤ z i j₁)
    {order : List (Fin d × Fin (n + 1))}
    (hlen : order.length = d * n)
    (hnodup : order.Nodup)
    (hmem : ∀ p : Fin d × Fin (n + 1), p ∈ order ↔ 1 ≤ p.2.val)
    (hpw : order.Pairwise (leKey z)) :
    let π : Fin (d * n) → Fin d := fun k => (order.get (k.cast hlen.symm)).1
    IsMovement π ∧
    (∀ k : Fin (d * n), gridPt π (k.val + 1) (π k) = (order.get (k.cast hlen.symm)).2) ∧
    (∀ k k' : Fin (d * n), k ≤ k' →
      z (π k') (gridPt π (k'.val + 1) (π k')) ≤ z (π k) (gridPt π (k.val + 1) (π k))) := by
  intro π
  have hle_col : ∀ {k₁ k₂ : Fin (d * n)}, k₁ < k₂ →
      (order.get (k₁.cast hlen.symm)).1 = (order.get (k₂.cast hlen.symm)).1 →
      (order.get (k₁.cast hlen.symm)).2 < (order.get (k₂.cast hlen.symm)).2 := by
    intro k₁ k₂ hlt hsame
    have hkey : leKey z (order.get (k₁.cast hlen.symm)) (order.get (k₂.cast hlen.symm)) :=
      List.pairwise_iff_get.mp hpw (k₁.cast hlen.symm) (k₂.cast hlen.symm) hlt
    set p := order.get (k₁.cast hlen.symm)
    set q := order.get (k₂.cast hlen.symm)
    have hp1 : 1 ≤ p.2.val := (hmem p).mp (List.get_mem ..)
    have hq1 : 1 ≤ q.2.val := (hmem q).mp (List.get_mem ..)
    rcases hkey with hzlt | ⟨_, hrow_lt | ⟨_, hcol_lt⟩⟩
    · by_contra hge
      have hle : q.2 ≤ p.2 := not_lt.mp hge
      have := hz p.1 q.2 p.2 hq1 hle
      rw [← hsame] at hzlt
      linarith
    · exact absurd hsame (ne_of_lt hrow_lt)
    · exact hcol_lt
  have hget_inj : Function.Injective (fun k : Fin (d * n) => order.get (k.cast hlen.symm)) := by
    intro k₁ k₂ heq
    have := (List.nodup_iff_injective_get.mp hnodup) heq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hπ : IsMovement π := by
    intro i
    have hbij : (Finset.univ.filter (fun t : Fin (d * n) => π t = i)).card =
        (Finset.univ.filter (fun j : Fin (n + 1) => 1 ≤ j.val)).card := by
      apply Finset.card_bij (fun t _ => (order.get (t.cast hlen.symm)).2)
      · intro t _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmem _).mp (List.get_mem ..)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        apply hget_inj
        exact Prod.ext (ht₁.trans ht₂.symm) heq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hmem_ij : (i, j) ∈ order := (hmem (i, j)).mpr hj
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem_ij
        have hget_cast : order.get ((idx.cast hlen).cast hlen.symm) = (i, j) := by
          simpa using hidx
        refine ⟨idx.cast hlen, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (order.get ((idx.cast hlen).cast hlen.symm)).1 = i
          rw [hget_cast]
        · rw [hget_cast]
    rw [hbij]
    have hcard : (Finset.univ.filter (fun j : Fin (n + 1) => 1 ≤ j.val)).card =
        (Finset.univ.erase (0 : Fin (n + 1))).card := by
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor <;> intro h
      · intro h0; subst h0; simp at h
      · have : j.val ≠ 0 := fun hv => h (Fin.ext hv)
        omega
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hgrid : ∀ k : Fin (d * n), gridPt π (k.val + 1) (π k) = (order.get (k.cast hlen.symm)).2 := by
    intro k
    ext
    rw [gridPt_val_eq hπ]
    set j := (order.get (k.cast hlen.symm)).2
    have hbij : (Finset.univ.filter (fun t : Fin (d * n) => t.val < k.val + 1 ∧ π t = π k)).card =
        (Finset.univ.filter (fun j' : Fin (n + 1) => 1 ≤ j'.val ∧ j'.val ≤ j.val)).card := by
      apply Finset.card_bij (fun t _ => (order.get (t.cast hlen.symm)).2)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        refine ⟨(hmem _).mp (List.get_mem ..), ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht.1) with hEq | hLt
        · have htk : t = k := Fin.ext hEq
          subst htk; exact le_refl _
        · exact (hle_col (Fin.lt_def.mpr hLt) ht.2).le
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        apply hget_inj
        exact Prod.ext (ht₁.2.trans ht₂.2.symm) heq
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        have hmem' : (π k, j') ∈ order := (hmem _).mpr hj'.1
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem'
        set t : Fin (d * n) := idx.cast hlen
        have ht_eq : order.get (t.cast hlen.symm) = (π k, j') := by simpa [t] using hidx
        have hpi_t : π t = π k := by
          change (order.get (t.cast hlen.symm)).1 = π k
          rw [ht_eq]
        refine ⟨t, ?_, by rw [ht_eq]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hpi_t⟩
        by_contra hge
        have hlt : k < t := Fin.lt_def.mpr (by omega)
        have hcol_lt := hle_col hlt hpi_t.symm
        rw [ht_eq] at hcol_lt
        exact absurd hcol_lt (not_lt.mpr hj'.2)
    rw [hbij]
    have hcard : (Finset.univ.filter (fun j' : Fin (n + 1) => 1 ≤ j'.val ∧ j'.val ≤ j.val)).card =
        (Finset.Icc 1 j.val).card := by
      apply Finset.card_bij (fun j' _ => j'.val)
      · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        exact Finset.mem_Icc.mpr hj'
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hm'.1, hm'.2⟩
    rw [hcard, Nat.card_Icc]; omega
  refine ⟨hπ, hgrid, ?_⟩
  intro k k' hle
  rw [hgrid k, hgrid k']
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact leKey_z_ge (List.pairwise_iff_get.mp hpw (k.cast hlen.symm) (k'.cast hlen.symm) hlt)

/-! ### Exact execution of the loops in `alg1Prog` -/

private lemma z_inner_loop_spec {d n : ℕ} (a s : Fin d → Fin (n + 1) → ℝ) (i : Fin d)
    (js : List (Fin (n + 1))) (z0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    let res := (forIn js z0 fun (j : Fin (n + 1)) (z : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      if h : j.val = 0 then
        pure (ForInStep.yield z)
      else do
        let num ← rsub (s i j) (s i ⟨j.val - 1, by omega⟩)
        let den ← rsub (a i j) (a i ⟨j.val - 1, by omega⟩)
        let q ← LNTopology.Hermetization.rdiv num den
        pure (ForInStep.yield (Function.update z i (Function.update (z i) j q)))).run t
    res.2 ≤ t + 4 * js.length ∧
    ∀ i' j', res.1 i' j' =
      if i' = i ∧ j' ∈ js ∧ j'.val ≠ 0 then Zmap a s i j' else z0 i' j' := by
  induction js generalizing z0 t with
  | nil =>
    rw [sm_forIn_nil]
    exact ⟨by simp, fun i' j' => by simp⟩
  | cons j js ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick]
    by_cases hj : j.val = 0
    · simp only [dif_pos hj, sm_pure]
      have hsub := ih z0 (t + 1)
      refine ⟨by have := hsub.1; simp only [List.length_cons]; omega, ?_⟩
      intro i' j'
      rw [hsub.2 i' j']
      by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
      · rw [if_neg hcond]
        have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
          rintro ⟨rfl, hmem, hne⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hne hj
          · exact hcond ⟨rfl, hmem', hne⟩
        rw [if_neg hnot]
    · simp only [dif_neg hj, sm_bind, sm_rsub, sm_rdiv, sm_pure]
      set q := (s i j - s i ⟨j.val - 1, by omega⟩) / (a i j - a i ⟨j.val - 1, by omega⟩)
      have hq : q = Zmap a s i j := by unfold Zmap; rw [dif_neg hj]
      set z1 := Function.update z0 i (Function.update (z0 i) j q)
      have hsub := ih z1 (t + 1 + 1 + 1 + 1)
      refine ⟨by have := hsub.1; simp only [List.length_cons]; omega, ?_⟩
      intro i' j'
      rw [hsub.2 i' j']
      by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
      · rw [if_neg hcond]
        by_cases hcur : i' = i ∧ j' = j
        · rcases hcur with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, List.mem_cons_self .., hj⟩]
          simp [z1, hq]
        · have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
            rintro ⟨rfl, hmem, hne⟩
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hcur ⟨rfl, rfl⟩
            · exact hcond ⟨rfl, hmem', hne⟩
          rw [if_neg hnot]
          dsimp [z1]
          by_cases hi' : i' = i
          · subst hi'
            have hj' : j' ≠ j := fun h => hcur ⟨rfl, h⟩
            simp [Function.update, hj']
          · simp [Function.update, hi']

private lemma z_outer_loop_spec {d n : ℕ} (a s : Fin d → Fin (n + 1) → ℝ)
    (is : List (Fin d)) (z0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    let res := (forIn is z0 fun (i : Fin d) (z : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      let z ← forIn (List.finRange (n + 1)) z fun (j : Fin (n + 1)) (z : Fin d → Fin (n + 1) → ℝ) => do
        LNTopology.Hermetization.tick 1
        if h : j.val = 0 then
          pure (ForInStep.yield z)
        else do
          let num ← rsub (s i j) (s i ⟨j.val - 1, by omega⟩)
          let den ← rsub (a i j) (a i ⟨j.val - 1, by omega⟩)
          let q ← LNTopology.Hermetization.rdiv num den
          pure (ForInStep.yield (Function.update z i (Function.update (z i) j q)))
      pure (ForInStep.yield z)).run t
    res.2 ≤ t + is.length * (1 + 4 * (n + 1)) ∧
    ∀ i' j', res.1 i' j' =
      if i' ∈ is ∧ j'.val ≠ 0 then Zmap a s i' j' else z0 i' j' := by
  induction is generalizing z0 t with
  | nil =>
    rw [sm_forIn_nil]
    exact ⟨by simp, fun i' j' => by simp⟩
  | cons i is ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    have hinner := z_inner_loop_spec a s i (List.finRange (n + 1)) z0 (t + 1)
    set res1 := (forIn (List.finRange (n + 1)) z0 fun (j : Fin (n + 1)) (z : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      if h : j.val = 0 then
        pure (ForInStep.yield z)
      else do
        let num ← rsub (s i j) (s i ⟨j.val - 1, by omega⟩)
        let den ← rsub (a i j) (a i ⟨j.val - 1, by omega⟩)
        let q ← LNTopology.Hermetization.rdiv num den
        pure (ForInStep.yield (Function.update z i (Function.update (z i) j q)))).run (t + 1)
    have hsub := ih res1.1 res1.2
    refine ⟨?_, ?_⟩
    · have ht1 : res1.2 ≤ t + 1 + 4 * (n + 1) := by
        simpa [List.length_finRange] using hinner.1
      have ht2 := hsub.1
      simp only [List.length_cons]
      nlinarith
    · intro i' j'
      rw [hsub.2 i' j', hinner.2 i' j']
      by_cases hmem : i' ∈ is ∧ j'.val ≠ 0
      · rw [if_pos hmem, if_pos ⟨List.mem_cons_of_mem i hmem.1, hmem.2⟩]
      · rw [if_neg hmem]
        by_cases hi' : i' = i ∧ j'.val ≠ 0
        · rw [if_pos ⟨hi'.1, List.mem_finRange j', hi'.2⟩,
              if_pos ⟨hi'.1 ▸ List.mem_cons_self .., hi'.2⟩, hi'.1]
        · have h1 : ¬ (i' = i ∧ j' ∈ List.finRange (n + 1) ∧ j'.val ≠ 0) :=
            fun h => hi' ⟨h.1, h.2.2⟩
          have h2 : ¬ (i' ∈ i :: is ∧ j'.val ≠ 0) := by
            rintro ⟨hm, hne⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hi' ⟨rfl, hne⟩
            · exact hmem ⟨hm', hne⟩
          rw [if_neg h1, if_neg h2]

private lemma walk_loop_spec {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (φ : (Fin d → ℝ) → ℝ) {order : List (Fin d × Fin (n + 1))}
    (hlen : order.length = d * n)
    (π : Fin (d * n) → Fin d) (hπ : IsMovement π)
    (hπ_def : ∀ k : Fin (d * n), π k = (order.get (k.cast hlen.symm)).1)
    (k : ℕ) (hk : k ≤ d * n)
    (θ0 : Fin d → Fin (n + 1) → ℝ)
    (hθ0 : ∀ i (j : Fin (n + 1)), 1 ≤ j.val → j.val ≤ (gridPt π k i).val →
      θ0 i j = theta a φ π i j)
    (t : ℕ) :
    let st0 : (Fin d → Fin (n + 1)) × ℝ × (Fin d → Fin (n + 1) → ℝ) :=
      (gridPt π k, φ (fun i' => a i' (gridPt π k i')), θ0)
    let res := (forIn (order.drop k) st0
      fun (e : Fin d × Fin (n + 1)) (st : (Fin d → Fin (n + 1)) × ℝ × (Fin d → Fin (n + 1) → ℝ)) => do
        LNTopology.Hermetization.tick 1
        let i := e.1
        let jo := st.1 i
        let jn : Fin (n + 1) := ⟨min (jo.val + 1) n, by omega⟩
        let g' := Function.update st.1 i jn
        let φCur ← phiAt φ (fun i' => a i' (g' i'))
        let num ← rsub φCur st.2.1
        let den ← rsub (a i jn) (a i jo)
        let q ← LNTopology.Hermetization.rdiv num den
        let θ' := Function.update st.2.2 i (Function.update (st.2.2 i) jn q)
        pure (ForInStep.yield (g', φCur, θ'))).run t
    res.2 = t + 5 * (d * n - k) ∧
    ∀ i (j : Fin (n + 1)), 1 ≤ j.val → res.1.2.2 i j = theta a φ π i j := by
  induction hrem : d * n - k generalizing k θ0 t with
  | zero =>
    have hkeq : k = d * n := by omega
    subst hkeq
    have hdrop : order.drop (d * n) = [] := by
      rw [List.drop_eq_nil_iff, hlen]
    rw [hdrop]
    refine ⟨rfl, ?_⟩
    intro i j hj
    apply hθ0 i j hj
    rw [gridPt_last hπ i]
    exact Nat.le_of_lt_succ j.isLt
  | succ rem ih =>
    have hk_lt : k < d * n := by omega
    have hk_ord : k < order.length := hlen ▸ hk_lt
    have hdrop : order.drop k = order.get ⟨k, hk_ord⟩ :: order.drop (k + 1) :=
      List.drop_eq_getElem_cons hk_ord
    rw [hdrop]
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_phiAt, sm_rsub, sm_rdiv, sm_pure]
    set kf : Fin (d * n) := ⟨k, hk_lt⟩
    have hi_eq : (order.get ⟨k, hk_ord⟩).1 = π kf := (hπ_def kf).symm
    set i := (order.get ⟨k, hk_ord⟩).1
    have hjo_lt : (gridPt π k i).val < n := by
      rw [hi_eq]; exact gridPt_lt_n_of_step hπ kf
    set jn : Fin (n + 1) := ⟨min ((gridPt π k i).val + 1) n, by omega⟩
    have hjn_val : jn.val = (gridPt π k i).val + 1 := Nat.min_eq_left (by omega)
    have hjn_eq : jn = gridPt π (k + 1) i := by
      ext; rw [hjn_val, hi_eq]; exact (gridPt_succ_eq hπ kf).symm
    have hg'_eq : Function.update (gridPt π k) i jn = gridPt π (k + 1) := by
      funext i'
      by_cases h : i' = i
      · subst h; simp [Function.update, hjn_eq]
      · simp only [Function.update, dif_neg h]
        rw [hi_eq] at h
        exact (gridPt_succ_ne hπ kf h).symm
    set q := (φ (fun i' => a i' (Function.update (gridPt π k) i jn i')) -
        φ (fun i' => a i' (gridPt π k i'))) / (a i jn - a i (gridPt π k i))
    have hq_eq : q = theta a φ π i jn := by
      unfold theta
      have hsInf : sInf {m : ℕ | jn.val ≤ (gridPt π m i).val} = k + 1 := by
        rw [hjn_eq, hi_eq]
        exact sInf_gridPt_eq hπ kf
      dsimp only [q]
      rw [hsInf, hg'_eq]
      have hjm : (⟨jn.val - 1, by omega⟩ : Fin (n + 1)) = gridPt π k i := by
        ext; simp [hjn_val]
      simp [hjm]
    set θ1 := Function.update θ0 i (Function.update (θ0 i) jn q)
    have hθ1 : ∀ i' (j' : Fin (n + 1)), 1 ≤ j'.val → j'.val ≤ (gridPt π (k + 1) i').val →
        θ1 i' j' = theta a φ π i' j' := by
      intro i' j' hj'1 hj'le
      by_cases h : i' = i
      · subst h
        rw [← hjn_eq] at hj'le
        by_cases hj' : j' = jn
        · subst hj'; simp [θ1, hq_eq]
        · have hj'lt : j'.val ≤ (gridPt π k i).val := by
            have : j'.val ≠ jn.val := fun hv => hj' (Fin.ext hv)
            omega
          simp only [θ1, Function.update, ↓reduceDIte, dif_neg hj']
          exact hθ0 i j' hj'1 hj'lt
      · have hne_pi : i' ≠ π kf := hi_eq ▸ h
        rw [gridPt_succ_ne hπ kf hne_pi] at hj'le
        simp only [θ1, Function.update, dif_neg h]
        exact hθ0 i' j' hj'1 hj'le
    have hsub := ih (k + 1) (by omega) θ1 hθ1 (t + 1 + 1 + 1 + 1 + 1) (by omega)
    have hst_eq : (Function.update (gridPt π k) i jn,
        φ (fun i' => a i' (Function.update (gridPt π k) i jn i')), θ1) =
        (gridPt π (k + 1), φ (fun i' => a i' (gridPt π (k + 1) i')), θ1) := by
      simp [hg'_eq]
    rw [hst_eq]
    refine ⟨?_, hsub.2⟩
    rw [hsub.1]; omega

private lemma alpha_inner_loop_spec {d n : ℕ} (θ : Fin d → Fin (n + 1) → ℝ) (i : Fin d)
    (js : List (Fin (n + 1))) (α0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    let res := (forIn js α0 fun (j : Fin (n + 1)) (α : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      if j.val = 0 then
        pure (ForInStep.yield α)
      else if h : j.val < n then do
        let v ← rsub (θ i j) (θ i ⟨j.val + 1, by omega⟩)
        pure (ForInStep.yield (Function.update α i (Function.update (α i) j v)))
      else
        pure (ForInStep.yield (Function.update α i (Function.update (α i) j (θ i j))))).run t
    res.2 ≤ t + 2 * js.length ∧
    ∀ i' j', res.1 i' j' =
      if i' = i ∧ j' ∈ js ∧ j'.val ≠ 0 then
        (if h : j'.val < n then θ i j' - θ i ⟨j'.val + 1, by omega⟩ else θ i j')
      else α0 i' j' := by
  induction js generalizing α0 t with
  | nil =>
    rw [sm_forIn_nil]
    exact ⟨by simp, fun i' j' => by simp⟩
  | cons j js ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick]
    by_cases hj0 : j.val = 0
    · simp only [if_pos hj0, sm_pure]
      have hsub := ih α0 (t + 1)
      refine ⟨by have := hsub.1; simp only [List.length_cons]; omega, ?_⟩
      intro i' j'
      rw [hsub.2 i' j']
      by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
      · rw [if_neg hcond]
        have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
          rintro ⟨rfl, hmem, hne⟩
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact hne hj0
          · exact hcond ⟨rfl, hm, hne⟩
        rw [if_neg hnot]
    · simp only [if_neg hj0]
      by_cases hjn : j.val < n
      · simp only [dif_pos hjn, sm_bind, sm_rsub, sm_pure]
        set α1 := Function.update α0 i (Function.update (α0 i) j (θ i j - θ i ⟨j.val + 1, by omega⟩))
        have hsub := ih α1 (t + 1 + 1)
        refine ⟨by have := hsub.1; simp only [List.length_cons]; omega, ?_⟩
        intro i' j'
        rw [hsub.2 i' j']
        by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
        · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
        · rw [if_neg hcond]
          by_cases hcur : i' = i ∧ j' = j
          · rcases hcur with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, List.mem_cons_self .., hj0⟩, dif_pos hjn]
            simp [α1]
          · have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
              rintro ⟨rfl, hm, hne⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hcur ⟨rfl, rfl⟩
              · exact hcond ⟨rfl, hm', hne⟩
            rw [if_neg hnot]
            dsimp [α1]
            by_cases hi' : i' = i
            · subst hi'; simp [Function.update, show j' ≠ j from fun h => hcur ⟨rfl, h⟩]
            · simp [Function.update, hi']
      · simp only [dif_neg hjn, sm_pure]
        set α1 := Function.update α0 i (Function.update (α0 i) j (θ i j))
        have hsub := ih α1 (t + 1)
        refine ⟨by have := hsub.1; simp only [List.length_cons]; omega, ?_⟩
        intro i' j'
        rw [hsub.2 i' j']
        by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
        · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
        · rw [if_neg hcond]
          by_cases hcur : i' = i ∧ j' = j
          · rcases hcur with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, List.mem_cons_self .., hj0⟩, dif_neg hjn]
            simp [α1]
          · have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
              rintro ⟨rfl, hm, hne⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hcur ⟨rfl, rfl⟩
              · exact hcond ⟨rfl, hm', hne⟩
            rw [if_neg hnot]
            dsimp [α1]
            by_cases hi' : i' = i
            · subst hi'; simp [Function.update, show j' ≠ j from fun h => hcur ⟨rfl, h⟩]
            · simp [Function.update, hi']

private lemma alpha_outer_loop_spec {d n : ℕ} (θ : Fin d → Fin (n + 1) → ℝ)
    (is : List (Fin d)) (α0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    let res := (forIn is α0 fun (i : Fin d) (α : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      let α ← forIn (List.finRange (n + 1)) α fun (j : Fin (n + 1)) (α : Fin d → Fin (n + 1) → ℝ) => do
        LNTopology.Hermetization.tick 1
        if j.val = 0 then
          pure (ForInStep.yield α)
        else if h : j.val < n then do
          let v ← rsub (θ i j) (θ i ⟨j.val + 1, by omega⟩)
          pure (ForInStep.yield (Function.update α i (Function.update (α i) j v)))
        else
          pure (ForInStep.yield (Function.update α i (Function.update (α i) j (θ i j))))
      pure (ForInStep.yield α)).run t
    res.2 ≤ t + is.length * (1 + 2 * (n + 1)) ∧
    ∀ i' j', res.1 i' j' =
      if i' ∈ is ∧ j'.val ≠ 0 then
        (if h : j'.val < n then θ i' j' - θ i' ⟨j'.val + 1, by omega⟩ else θ i' j')
      else α0 i' j' := by
  induction is generalizing α0 t with
  | nil =>
    rw [sm_forIn_nil]
    exact ⟨by simp, fun i' j' => by simp⟩
  | cons i is ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    have hinner := alpha_inner_loop_spec θ i (List.finRange (n + 1)) α0 (t + 1)
    set res1 := (forIn (List.finRange (n + 1)) α0 fun (j : Fin (n + 1)) (α : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      if j.val = 0 then
        pure (ForInStep.yield α)
      else if h : j.val < n then do
        let v ← rsub (θ i j) (θ i ⟨j.val + 1, by omega⟩)
        pure (ForInStep.yield (Function.update α i (Function.update (α i) j v)))
      else
        pure (ForInStep.yield (Function.update α i (Function.update (α i) j (θ i j))))).run (t + 1)
    have hsub := ih res1.1 res1.2
    refine ⟨?_, ?_⟩
    · have ht1 : res1.2 ≤ t + 1 + 2 * (n + 1) := by
        simpa [List.length_finRange] using hinner.1
      have ht2 := hsub.1
      simp only [List.length_cons]
      nlinarith
    · intro i' j'
      rw [hsub.2 i' j', hinner.2 i' j']
      by_cases hmem : i' ∈ is ∧ j'.val ≠ 0
      · rw [if_pos hmem, if_pos ⟨List.mem_cons_of_mem i hmem.1, hmem.2⟩]
      · rw [if_neg hmem]
        by_cases hi' : i' = i ∧ j'.val ≠ 0
        · rw [if_pos ⟨hi'.1, List.mem_finRange j', hi'.2⟩,
              if_pos ⟨hi'.1 ▸ List.mem_cons_self .., hi'.2⟩, hi'.1]
        · have h1 : ¬ (i' = i ∧ j' ∈ List.finRange (n + 1) ∧ j'.val ≠ 0) :=
            fun h => hi' ⟨h.1, h.2.2⟩
          have h2 : ¬ (i' ∈ i :: is ∧ j'.val ≠ 0) := by
            rintro ⟨hm, hne⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hi' ⟨rfl, hne⟩
            · exact hmem ⟨hm', hne⟩
          rw [if_neg h1, if_neg h2]

private lemma b_inner_loop_spec {d n : ℕ} (a α : Fin d → Fin (n + 1) → ℝ) (i : Fin d)
    (js : List (Fin (n + 1))) (acc : ℝ) (t : ℕ) :
    (forIn js acc fun (j : Fin (n + 1)) (r : ℝ) => do
      LNTopology.Hermetization.tick 1
      let p ← LNTopology.Hermetization.rmul (α i j) (a i 0)
      let r' ← radd r p
      pure (ForInStep.yield r')).run t =
      (acc + (js.map fun j => α i j * a i 0).sum, t + 3 * js.length) := by
  induction js generalizing acc t with
  | nil =>
    rw [sm_forIn_nil]
    simp
  | cons j js ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_rmul, sm_radd, sm_pure]
    rw [ih]
    refine Prod.ext ?_ (by simp only [List.length_cons]; omega)
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma b_outer_loop_spec {d n : ℕ} (a α : Fin d → Fin (n + 1) → ℝ)
    (is : List (Fin d)) (acc : ℝ) (t : ℕ) :
    (forIn is acc fun (i : Fin d) (r : ℝ) => do
      LNTopology.Hermetization.tick 1
      let r' ← forIn (List.finRange (n + 1)) r fun (j : Fin (n + 1)) (r : ℝ) => do
        LNTopology.Hermetization.tick 1
        let p ← LNTopology.Hermetization.rmul (α i j) (a i 0)
        let r' ← radd r p
        pure (ForInStep.yield r')
      pure (ForInStep.yield r')).run t =
      (acc + (is.map fun i => ∑ j : Fin (n + 1), α i j * a i 0).sum,
        t + is.length * (1 + 3 * (n + 1))) := by
  induction is generalizing acc t with
  | nil =>
    rw [sm_forIn_nil]
    simp
  | cons i is ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    rw [b_inner_loop_spec, ih]
    refine Prod.ext ?_ ?_
    · have hfin : ((List.finRange (n + 1)).map fun j => α i j * a i 0).sum =
          ∑ j : Fin (n + 1), α i j * a i 0 := by
        rw [Fin.sum_univ_def]
      rw [hfin]
      simp only [List.map_cons, List.sum_cons]
      ring
    · simp only [List.length_finRange, List.length_cons]
      ring

private lemma alg1Prog_spec {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (s : Fin d → Fin (n + 1) → ℝ) (hs : s ∈ Q a) :
    ∃ π : Fin (d * n) → Fin d,
      IsMovement π ∧
      (∀ k k' : Fin (d * n), k ≤ k' →
        Zmap a s (π k') (gridPt π (k'.val + 1) (π k')) ≤
          Zmap a s (π k) (gridPt π (k.val + 1) (π k))) ∧
      ((alg1Prog a φ s).run 0).1 = (alphaPi a φ π, bPi a φ π) ∧
      ((alg1Prog a φ s).run 0).2 ≤ 40 * d * n * (Nat.log 2 d + 1) := by
  have hz_anti := zmap_antitone_on_Q ha hs
  let zProg : StateM ℕ (Fin d → Fin (n + 1) → ℝ) :=
    forIn (List.finRange d) (fun _ _ => (1 : ℝ)) fun (i : Fin d) (z : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      let z ← forIn (List.finRange (n + 1)) z fun (j : Fin (n + 1)) (z : Fin d → Fin (n + 1) → ℝ) => do
        LNTopology.Hermetization.tick 1
        if h : j.val = 0 then
          pure (ForInStep.yield z)
        else do
          let num ← rsub (s i j) (s i ⟨j.val - 1, by omega⟩)
          let den ← rsub (a i j) (a i ⟨j.val - 1, by omega⟩)
          let q ← LNTopology.Hermetization.rdiv num den
          pure (ForInStep.yield (Function.update z i (Function.update (z i) j q)))
      pure (ForInStep.yield z)
  have hz_loop := z_outer_loop_spec a s (List.finRange d) (fun _ _ => 1) 0
  set z_res := zProg.run 0
  have hz_eq : z_res.1 = Zmap a s := by
    funext i j
    rw [hz_loop.2 i j]
    by_cases hj : j.val = 0
    · rw [if_neg (fun h => h.2 hj)]
      unfold Zmap; rw [dif_pos hj]
    · rw [if_pos ⟨List.mem_finRange i, hj⟩]
  have hm_spec := mergeRange_spec hn (Zmap a s) hz_anti d hd 0 (by omega) z_res.2
  set m_res := (mergeRange (Zmap a s) 0 d).run z_res.2
  have hm_mem : ∀ p : Fin d × Fin (n + 1), p ∈ m_res.1 ↔ 1 ≤ p.2.val := by
    intro p
    rw [hm_spec.2.2.2.1 p]
    exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, by simp, h⟩⟩
  have hord := order_movement_props hz_anti hm_spec.2.1 hm_spec.2.2.1 hm_mem hm_spec.2.2.2.2
  set π : Fin (d * n) → Fin d := fun k => (m_res.1.get (k.cast hm_spec.2.1.symm)).1
  rcases hord with ⟨hπ, _hgrid, hsort⟩
  have hwalk := walk_loop_spec a φ hm_spec.2.1 π hπ (fun _ => rfl) 0 (Nat.zero_le _)
    (fun _ _ => 0) (fun i j hj1 hjle => by
      rw [gridPt_zero] at hjle; simp only [Fin.val_zero] at hjle; omega) (m_res.2 + 1)
  have hdrop0 : m_res.1.drop 0 = m_res.1 := List.drop_zero
  have hg0 : gridPt π 0 = fun _ => 0 := by funext i; exact gridPt_zero π i
  let walkProg : List (Fin d × Fin (n + 1)) → ℝ →
      StateM ℕ ((Fin d → Fin (n + 1)) × ℝ × (Fin d → Fin (n + 1) → ℝ)) :=
    fun order φ₀ =>
      forIn order ((fun _ : Fin d => (0 : Fin (n + 1))), φ₀, (fun _ _ => (0 : ℝ)))
        fun (e : Fin d × Fin (n + 1)) (st : (Fin d → Fin (n + 1)) × ℝ × (Fin d → Fin (n + 1) → ℝ)) => do
          LNTopology.Hermetization.tick 1
          let i := e.1
          let jo := st.1 i
          let jn : Fin (n + 1) := ⟨min (jo.val + 1) n, by omega⟩
          let g' := Function.update st.1 i jn
          let φCur ← phiAt φ (fun i' => a i' (g' i'))
          let num ← rsub φCur st.2.1
          let den ← rsub (a i jn) (a i jo)
          let q ← LNTopology.Hermetization.rdiv num den
          let θ' := Function.update st.2.2 i (Function.update (st.2.2 i) jn q)
          pure (ForInStep.yield (g', φCur, θ'))
  set w_res := (walkProg m_res.1 (φ (fun i => a i 0))).run (m_res.2 + 1)
  have hwalk' : w_res.2 = m_res.2 + 1 + 5 * (d * n) ∧
      ∀ i (j : Fin (n + 1)), 1 ≤ j.val → w_res.1.2.2 i j = theta a φ π i j := by
    have heq_w : w_res = (forIn (m_res.1.drop 0)
      (gridPt π 0, φ (fun i' => a i' (gridPt π 0 i')), fun _ _ => (0 : ℝ))
      fun (e : Fin d × Fin (n + 1)) (st : (Fin d → Fin (n + 1)) × ℝ × (Fin d → Fin (n + 1) → ℝ)) => do
        LNTopology.Hermetization.tick 1
        let i := e.1
        let jo := st.1 i
        let jn : Fin (n + 1) := ⟨min (jo.val + 1) n, by omega⟩
        let g' := Function.update st.1 i jn
        let φCur ← phiAt φ (fun i' => a i' (g' i'))
        let num ← rsub φCur st.2.1
        let den ← rsub (a i jn) (a i jo)
        let q ← LNTopology.Hermetization.rdiv num den
        let θ' := Function.update st.2.2 i (Function.update (st.2.2 i) jn q)
        pure (ForInStep.yield (g', φCur, θ'))).run (m_res.2 + 1) := by
      dsimp only [w_res, walkProg]; rw [hdrop0, hg0]
    rw [heq_w]
    exact ⟨by simpa only [Nat.sub_zero] using hwalk.1, hwalk.2⟩
  let alphaProg : (Fin d → Fin (n + 1) → ℝ) → StateM ℕ (Fin d → Fin (n + 1) → ℝ) :=
    fun θ =>
      forIn (List.finRange d) (fun _ _ => (0 : ℝ))
        fun (i : Fin d) (α : Fin d → Fin (n + 1) → ℝ) => do
          LNTopology.Hermetization.tick 1
          let α ← forIn (List.finRange (n + 1)) α fun (j : Fin (n + 1)) (α : Fin d → Fin (n + 1) → ℝ) => do
            LNTopology.Hermetization.tick 1
            if j.val = 0 then
              pure (ForInStep.yield α)
            else if h : j.val < n then do
              let v ← rsub (θ i j) (θ i ⟨j.val + 1, by omega⟩)
              pure (ForInStep.yield (Function.update α i (Function.update (α i) j v)))
            else
              pure (ForInStep.yield (Function.update α i (Function.update (α i) j (θ i j))))
          pure (ForInStep.yield α)
  let bProg : (Fin d → Fin (n + 1) → ℝ) → StateM ℕ ℝ :=
    fun α =>
      forIn (List.finRange d) (0 : ℝ) fun (i : Fin d) (r : ℝ) => do
        LNTopology.Hermetization.tick 1
        let r' ← forIn (List.finRange (n + 1)) r fun (j : Fin (n + 1)) (r : ℝ) => do
          LNTopology.Hermetization.tick 1
          let p ← LNTopology.Hermetization.rmul (α i j) (a i 0)
          let r' ← radd r p
          pure (ForInStep.yield r')
        pure (ForInStep.yield r')
  have hα_spec := alpha_outer_loop_spec w_res.1.2.2 (List.finRange d) (fun _ _ => 0) w_res.2
  set α_res := (alphaProg w_res.1.2.2).run w_res.2
  have hα_eq : α_res.1 = alphaPi a φ π := by
    funext i j
    rw [hα_spec.2 i j]
    unfold alphaPi
    by_cases hj0 : j.val = 0
    · rw [if_neg (fun h => h.2 hj0), if_pos hj0]
    · rw [if_pos ⟨List.mem_finRange i, hj0⟩, if_neg hj0]
      have hj1 : 1 ≤ j.val := by omega
      by_cases hjn : j.val < n
      · rw [dif_pos hjn, dif_pos hjn, hwalk'.2 i j hj1,
            hwalk'.2 i ⟨j.val + 1, by omega⟩ (by simp)]
      · rw [dif_neg hjn, dif_neg hjn, hwalk'.2 i j hj1]
  have halg_eq : alg1Prog a φ s = (do
      let z ← zProg
      let order ← mergeRange z 0 d
      let φ₀ ← phiAt φ (fun i => a i 0)
      let st ← walkProg order φ₀
      let α ← alphaProg st.2.2
      let acc ← bProg α
      let b ← rsub φ₀ acc
      pure (α, b)) := rfl
  have hrun : (alg1Prog a φ s).run 0 =
      ((α_res.1, φ (fun i => a i 0) -
          (0 + ((List.finRange d).map fun i => ∑ j : Fin (n + 1), α_res.1 i j * a i 0).sum)),
        α_res.2 + (List.finRange d).length * (1 + 3 * (n + 1)) + 1) := by
    rw [halg_eq]
    rw [sm_bind]
    change (do
      let order ← mergeRange z_res.1 0 d
      let φ₀ ← phiAt φ (fun i => a i 0)
      let st ← walkProg order φ₀
      let α ← alphaProg st.2.2
      let acc ← bProg α
      let b ← rsub φ₀ acc
      pure (α, b)).run z_res.2 = _
    rw [hz_eq, sm_bind]
    change (do
      let φ₀ ← phiAt φ (fun i => a i 0)
      let st ← walkProg m_res.1 φ₀
      let α ← alphaProg st.2.2
      let acc ← bProg α
      let b ← rsub φ₀ acc
      pure (α, b)).run m_res.2 = _
    rw [sm_bind, sm_phiAt, sm_bind]
    change (do
      let α ← alphaProg w_res.1.2.2
      let acc ← bProg α
      let b ← rsub (φ (fun i => a i 0)) acc
      pure (α, b)).run w_res.2 = _
    rw [sm_bind]
    change (do
      let acc ← bProg α_res.1
      let b ← rsub (φ (fun i => a i 0)) acc
      pure (α_res.1, b)).run α_res.2 = _
    rw [sm_bind]
    dsimp only [bProg]
    rw [b_outer_loop_spec, sm_bind, sm_rsub, sm_pure]
  refine ⟨π, hπ, hsort, ?_, ?_⟩
  · rw [hrun]
    dsimp only
    refine Prod.ext hα_eq ?_
    dsimp only
    rw [hα_eq, zero_add]
    unfold bPi ip
    congr 1
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [stairVtx, gridPt_zero, vtx]
  · rw [hrun]
    dsimp only
    simp only [List.length_finRange] at hz_loop hα_spec ⊢
    have ht1 : z_res.2 ≤ d * (1 + 4 * (n + 1)) := by simpa using hz_loop.1
    have hclog_le : Nat.clog 2 d ≤ Nat.log 2 d + 1 := by
      rw [Nat.clog_le_iff_le_pow (by omega)]
      exact (Nat.lt_pow_succ_log_self (by omega) d).le
    have ht2 : m_res.2 ≤ z_res.2 + 4 * d * n * (Nat.log 2 d + 1) := by
      have hclog2 : Nat.clog 2 d + 1 ≤ 2 * (Nat.log 2 d + 1) := by omega
      calc m_res.2 ≤ z_res.2 + 2 * d * n * (Nat.clog 2 d + 1) := hm_spec.1
        _ ≤ z_res.2 + 2 * d * n * (2 * (Nat.log 2 d + 1)) := by gcongr
        _ = z_res.2 + 4 * d * n * (Nat.log 2 d + 1) := by ring
    have ht3 : w_res.2 = m_res.2 + 1 + 5 * (d * n) := hwalk'.1
    have ht4 : α_res.2 ≤ w_res.2 + d * (1 + 2 * (n + 1)) := hα_spec.1
    have hd_le_dn : d ≤ d * n := Nat.le_mul_of_pos_right d hn
    have h1_le_dn : 1 ≤ d * n := by nlinarith
    have hdn_le : d * n ≤ d * n * (Nat.log 2 d + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith

/-! ## Section 5: Affine representation, concavity, validity & facetness -/

private lemma stairVtx_diff_eq {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (k : Fin (d * n))
    (i : Fin d) (l : Fin (n + 1)) :
    stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l =
      if i = π k ∧ gridPt π (k.val + 1) (π k) ≤ l then
        a (π k) (gridPt π (k.val + 1) (π k)) - a (π k) (gridPt π k.val (π k))
      else 0 := by
  by_cases hi : i = π k
  · have hj_succ : (gridPt π (k.val + 1) (π k)).val = (gridPt π k.val (π k)).val + 1 :=
      gridPt_succ_eq hπ k
    by_cases hjl : gridPt π (k.val + 1) (π k) ≤ l
    · rw [if_pos ⟨hi, hjl⟩]
      rw [hi]
      simp only [stairVtx, vtx]
      have hjml : gridPt π k.val (π k) ≤ l :=
        Fin.le_iff_val_le_val.mpr (by
          have : (gridPt π (k.val + 1) (π k)).val ≤ l.val := hjl
          omega)
      rw [min_eq_right hjl, min_eq_right hjml]
    · rw [if_neg (fun h => hjl h.2)]
      rw [hi]
      simp only [stairVtx, vtx]
      have hljm : l ≤ gridPt π k.val (π k) := Fin.le_iff_val_le_val.mpr (by
        have : l.val < (gridPt π (k.val + 1) (π k)).val := not_le.mp hjl
        omega)
      have hlj : l ≤ gridPt π (k.val + 1) (π k) := Fin.le_iff_val_le_val.mpr (by
        have : l.val ≤ (gridPt π k.val (π k)).val := hljm
        omega)
      rw [min_eq_left hlj, min_eq_left hljm, sub_self]
  · rw [if_neg (fun h => hi h.1)]
    simp only [stairVtx, gridPt_succ_ne hπ k hi, sub_self]

private lemma q_affine_staircase_comb {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    {π : Fin (d * n) → Fin d} (hπ : IsMovement π)
    {s' : Fin d → Fin (n + 1) → ℝ} (hs' : s' ∈ Q a) :
    ∃ μ : Fin (d * n + 1) → ℝ, ∑ k, μ k = 1 ∧
      ∑ k : Fin (d * n + 1), μ k • stairVtx (vtx a) π k.val = s' := by
  let zΘ : ℕ → ℝ := fun k =>
    if h : 1 ≤ k ∧ k ≤ d * n then
      Zmap a s' (π ⟨k - 1, by omega⟩) (gridPt π k (π ⟨k - 1, by omega⟩))
    else 0
  let μ : Fin (d * n + 1) → ℝ := fun k =>
    if k.val = 0 then 1 - zΘ 1
    else if k.val < d * n then zΘ k.val - zΘ (k.val + 1)
    else zΘ (d * n)
  have hdn : 1 ≤ d * n := by nlinarith
  have hsum_μ : ∑ k : Fin (d * n + 1), μ k = 1 := by
    rw [Fin.sum_univ_succ]
    have h0 : μ 0 = 1 - zΘ 1 := by simp [μ]
    rw [h0]
    have hrest : ∀ m : ℕ, m ≤ d * n →
        ∑ k : Fin m, (if k.val + 1 < d * n then zΘ (k.val + 1) - zΘ (k.val + 2)
          else zΘ (d * n)) =
        if m = 0 then 0 else if m < d * n then zΘ 1 - zΘ (m + 1) else zΘ 1 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), if_neg (Nat.succ_ne_zero m)]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte, zero_add]
          by_cases h1 : 1 < d * n
          · rw [if_pos h1, if_pos h1]
          · have h1eq : 1 = d * n := by omega
            rw [if_neg h1, if_neg h1, h1eq]
        · rw [if_neg hm0, if_pos (by omega)]
          by_cases hm1 : m + 1 < d * n
          · rw [if_pos hm1, if_pos hm1]; ring
          · have hmeq : m + 1 = d * n := by omega
            rw [if_neg hm1, if_neg hm1, hmeq]; ring
    have htail : ∑ k : Fin (d * n), μ k.succ =
        ∑ k : Fin (d * n), (if k.val + 1 < d * n then zΘ (k.val + 1) - zΘ (k.val + 2)
          else zΘ (d * n)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [μ]
    rw [htail, hrest (d * n) le_rfl, if_neg (by omega), if_neg (lt_irrefl _)]
    ring
  refine ⟨μ, hsum_μ, ?_⟩
  funext i l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have habel : ∀ m : ℕ, m ≤ d * n →
      (1 - zΘ 1) * stairVtx (vtx a) π 0 i l +
        ∑ k : Fin m, (zΘ (k.val + 1) - zΘ (k.val + 2)) * stairVtx (vtx a) π (k.val + 1) i l =
      stairVtx (vtx a) π 0 i l +
        (∑ k : Fin m, zΘ (k.val + 1) *
          (stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l)) -
        zΘ (m + 1) * stairVtx (vtx a) π m i l := by
    intro m hm
    induction m with
    | zero => simp; ring
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hprev := ih (by omega)
      linarith
  have hlhs : ∑ k : Fin (d * n + 1), μ k * stairVtx (vtx a) π k.val i l =
      stairVtx (vtx a) π 0 i l +
        ∑ k : Fin (d * n), zΘ (k.val + 1) *
          (stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l) := by
    rw [Fin.sum_univ_succ]
    have h0 : μ 0 = 1 - zΘ 1 := by simp [μ]
    rw [h0]
    simp only [Fin.val_zero]
    have htail : ∑ k : Fin (d * n), μ k.succ * stairVtx (vtx a) π k.succ.val i l =
        ∑ k : Fin (d * n), (zΘ (k.val + 1) - zΘ (k.val + 2)) * stairVtx (vtx a) π (k.val + 1) i l := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, μ, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hlt : k.val + 1 < d * n
      · rw [if_pos hlt]
      · rw [if_neg hlt]
        have heq : k.val + 1 = d * n := by omega
        have hz0 : zΘ (k.val + 2) = 0 := by
          dsimp [zΘ]; rw [dif_neg]; omega
        rw [heq, hz0, sub_zero]
    rw [htail, habel (d * n) le_rfl]
    have hz_end : zΘ (d * n + 1) = 0 := by dsimp [zΘ]; rw [dif_neg]; omega
    rw [hz_end, zero_mul, sub_zero]
  rw [hlhs]
  have hv0 : stairVtx (vtx a) π 0 i l = a i 0 := by
    simp [stairVtx, gridPt_zero, vtx]
  rw [hv0]
  have hterm : ∀ k : Fin (d * n),
      zΘ (k.val + 1) * (stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l) =
      if π k = i ∧ gridPt π (k.val + 1) i ≤ l then
        s' i (gridPt π (k.val + 1) i) - s' i (gridPt π k.val i)
      else 0 := by
    intro k
    rw [stairVtx_diff_eq a hπ k i l]
    by_cases hcond : π k = i ∧ gridPt π (k.val + 1) i ≤ l
    · rcases hcond with ⟨hpi, hle⟩
      have h1 : i = π k ∧ gridPt π (k.val + 1) (π k) ≤ l := ⟨hpi.symm, hpi ▸ hle⟩
      rw [if_pos h1, if_pos ⟨hpi, hle⟩]
      have hzΘ_k : zΘ (k.val + 1) = Zmap a s' i (gridPt π (k.val + 1) i) := by
        dsimp only [zΘ]
        rw [dif_pos ⟨by omega, by omega⟩]
        have hk_eq : (⟨k.val + 1 - 1, by omega⟩ : Fin (d * n)) = k := Fin.ext (by simp)
        rw [hk_eq, hpi]
      rw [hzΘ_k, hpi]
      set j := gridPt π (k.val + 1) i
      set jm := gridPt π k.val i
      have hj_succ : j.val = jm.val + 1 := by
        have := gridPt_succ_eq hπ k
        rwa [hpi] at this
      have hj0 : j.val ≠ 0 := by omega
      unfold Zmap
      rw [dif_neg hj0]
      have hjm_eq : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = jm := Fin.ext (by simp; omega)
      rw [hjm_eq]
      have hden : a i j - a i jm ≠ 0 :=
        (sub_pos.mpr (ha i (Fin.lt_def.mpr (by omega)))).ne'
      exact div_mul_cancel₀ _ hden
    · have h1 : ¬ (i = π k ∧ gridPt π (k.val + 1) (π k) ≤ l) := by
        rintro ⟨hpi, hle⟩
        exact hcond ⟨hpi.symm, hpi.symm ▸ hle⟩
      rw [if_neg h1, if_neg hcond, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin (d * n) => π k = i ∧ gridPt π (k.val + 1) i ≤ l),
        (s' i (gridPt π (k.val + 1) i) - s' i (gridPt π k.val i)) =
      ∑ m : Fin l.val, (s' i ⟨m.val + 1, by omega⟩ - s' i ⟨m.val, by omega⟩) := by
    apply Finset.sum_bij (fun k hk =>
      ⟨(gridPt π k.val i).val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hsucc := gridPt_succ_eq hπ k
        rw [hk.1] at hsucc
        have : (gridPt π (k.val + 1) i).val ≤ l.val := hk.2
        omega⟩)
    · intro k _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have heq' : (gridPt π k₁.val i).val = (gridPt π k₂.val i).val := by
        simpa using congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : (gridPt π (k₁.val + 1) i).val ≤ (gridPt π k₂.val i).val :=
          gridPt_mono π i (Nat.succ_le_of_lt hlt)
        have hs1 := gridPt_succ_eq hπ k₁
        rw [hk₁.1] at hs1
        omega
      · have h2 : (gridPt π (k₂.val + 1) i).val ≤ (gridPt π k₁.val i).val :=
          gridPt_mono π i (Nat.succ_le_of_lt hlt)
        have hs2 := gridPt_succ_eq hπ k₂
        rw [hk₂.1] at hs2
        omega
    · intro m _
      have hm_lt : m.val < l.val := m.isLt
      set target := m.val + 1
      have hdn_mem : d * n ∈ {t : ℕ | target ≤ (gridPt π t i).val} := by
        show target ≤ (gridPt π (d * n) i).val
        rw [gridPt_last hπ i]
        change m.val + 1 ≤ n
        omega
      have hne_set : {t : ℕ | target ≤ (gridPt π t i).val}.Nonempty := ⟨d * n, hdn_mem⟩
      set t₀ := sInf {t : ℕ | target ≤ (gridPt π t i).val}
      have ht₀_mem : target ≤ (gridPt π t₀ i).val := Nat.sInf_mem hne_set
      have ht₀_pos : 1 ≤ t₀ := by
        by_contra h0
        have : t₀ = 0 := by omega
        rw [this, gridPt_zero] at ht₀_mem
        simp [target] at ht₀_mem
      have ht₀_le : t₀ ≤ d * n := Nat.sInf_le hdn_mem
      set k : Fin (d * n) := ⟨t₀ - 1, by omega⟩
      have hk_val : k.val = t₀ - 1 := rfl
      have hprev_lt : (gridPt π k.val i).val < target := by
        by_contra hge
        have : t₀ ≤ k.val := Nat.sInf_le (show target ≤ (gridPt π k.val i).val from not_lt.mp hge)
        omega
      have hk1 : k.val + 1 = t₀ := by omega
      have hpi : π k = i := by
        by_contra hne
        have := gridPt_succ_ne hπ k (Ne.symm hne)
        rw [hk1] at this
        have : (gridPt π t₀ i).val = (gridPt π k.val i).val := congrArg Fin.val this
        omega
      have hsucc := gridPt_succ_eq hπ k
      rw [hpi, hk1] at hsucc
      have hkm : (gridPt π k.val i).val = m.val := by omega
      have hk_succ_val : (gridPt π (k.val + 1) i).val = m.val + 1 := by
        rw [hk1]; omega
      refine ⟨k, ?_, Fin.ext hkm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpi, Fin.le_iff_val_le_val.mpr (by omega)⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hsucc := gridPt_succ_eq hπ k
      rw [hk.1] at hsucc
      congr 2
      ext; simp [hsucc]
  rw [hsum_eq]
  have htelesc : ∀ r : ℕ, (hr : r ≤ n) →
      ∑ m : Fin r, (s' i ⟨m.val + 1, by omega⟩ - s' i ⟨m.val, by omega⟩) =
        s' i ⟨r, by omega⟩ - s' i 0 := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  rw [htelesc l.val (Nat.le_of_lt_succ l.isLt)]
  have hl_eq : (⟨l.val, by omega⟩ : Fin (n + 1)) = l := Fin.ext rfl
  rw [hl_eq, q_col_zero hs' i]
  ring

private lemma compact_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) :
    IsCompact (Q a) := by
  have hQ : Q a = Set.pi Set.univ (fun i => convexHull ℝ (Set.range (vtx a i))) := by
    ext s; simp [Q, prodSimplex]
  rw [hQ]
  exact isCompact_univ_pi fun i => (Set.finite_range (vtx a i)).isCompact_convexHull (𝕜 := ℝ)

private lemma concOn_bddAbove {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (x : Fin d → Fin (n + 1) → ℝ) :
    BddAbove {y : ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → Fin d → Fin (n + 1) → ℝ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ Q a) ∧
      ∑ k, w k • p k = x ∧ y = ∑ k, w k * phiBar φ (p k)} := by
  have hcont : Continuous (phiBar φ) :=
    hφ.comp (continuous_pi fun i => (continuous_apply (Fin.last n)).comp (continuous_apply i))
  obtain ⟨M, hM⟩ := ((compact_Q a).image hcont).bddAbove
  refine ⟨M, ?_⟩
  rintro y ⟨m, w, p, hw0, hw1, hp, _, rfl⟩
  calc ∑ k, w k * phiBar φ (p k)
      ≤ ∑ k, w k * M := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hM ⟨p k, hp k, rfl⟩) (hw0 k)
    _ = (∑ k, w k) * M := (Finset.sum_mul ..).symm
    _ = M := by rw [hw1, one_mul]

private lemma concOn_concave_on_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    {x y : Fin d → Fin (n + 1) → ℝ} (hx : x ∈ Q a) (hy : y ∈ Q a)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * concOn (Q a) (phiBar φ) x + t * concOn (Q a) (phiBar φ) y ≤
      concOn (Q a) (phiBar φ) ((1 - t) • x + t • y) := by
  set Sx := {v : ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → Fin d → Fin (n + 1) → ℝ),
    (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ Q a) ∧
    ∑ k, w k • p k = x ∧ v = ∑ k, w k * phiBar φ (p k)}
  set Sy := {v : ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → Fin d → Fin (n + 1) → ℝ),
    (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ Q a) ∧
    ∑ k, w k • p k = y ∧ v = ∑ k, w k * phiBar φ (p k)}
  set Sz := {v : ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → Fin d → Fin (n + 1) → ℝ),
    (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ Q a) ∧
    ∑ k, w k • p k = (1 - t) • x + t • y ∧ v = ∑ k, w k * phiBar φ (p k)}
  have hx_mem : phiBar φ x ∈ Sx := ⟨1, fun _ => 1, fun _ => x,
    fun _ => zero_le_one, by simp, fun _ => hx, by simp, by simp⟩
  have hy_mem : phiBar φ y ∈ Sy := ⟨1, fun _ => 1, fun _ => y,
    fun _ => zero_le_one, by simp, fun _ => hy, by simp, by simp⟩
  have hSx_ne : Sx.Nonempty := ⟨_, hx_mem⟩
  have hSy_ne : Sy.Nonempty := ⟨_, hy_mem⟩
  have hSz_bdd : BddAbove Sz := concOn_bddAbove a hφ _
  have hpair : ∀ u ∈ Sx, ∀ v ∈ Sy, (1 - t) * u + t * v ≤ sSup Sz := by
    rintro u ⟨m₁, w₁, p₁, hw₁0, hw₁1, hp₁, hcomb₁, rfl⟩
      v ⟨m₂, w₂, p₂, hw₂0, hw₂1, hp₂, hcomb₂, rfl⟩
    apply le_csSup hSz_bdd
    let w : Fin (m₁ + m₂) → ℝ := Fin.append (fun k => (1 - t) * w₁ k) (fun k => t * w₂ k)
    let p : Fin (m₁ + m₂) → Fin d → Fin (n + 1) → ℝ := Fin.append p₁ p₂
    refine ⟨m₁ + m₂, w, p, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
      · simp only [w, Fin.append_left]; exact mul_nonneg (by linarith) (hw₁0 k₁)
      · simp only [w, Fin.append_right]; exact mul_nonneg ht0 (hw₂0 k₂)
    · rw [Fin.sum_univ_add]
      simp only [w, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁1, hw₂1]
      ring
    · intro k
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
      · simp only [p, Fin.append_left]; exact hp₁ k₁
      · simp only [p, Fin.append_right]; exact hp₂ k₂
    · rw [Fin.sum_univ_add]
      simp only [w, p, Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum,
        hcomb₁, hcomb₂]
    · rw [Fin.sum_univ_add]
      simp only [w, p, Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
  change (1 - t) * sSup Sx + t * sSup Sy ≤ sSup Sz
  have h1 : ∀ u ∈ Sx, (1 - t) * u + t * sSup Sy ≤ sSup Sz := by
    intro u hu
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hpair u hu (phiBar φ y) hy_mem
    · have hle : sSup Sy ≤ (sSup Sz - (1 - t) * u) / t := by
        apply csSup_le hSy_ne
        intro v hv
        rw [le_div_iff₀ ht_pos]
        linarith [hpair u hu v hv]
      have := (le_div_iff₀ ht_pos).mp hle
      linarith
  rcases eq_or_lt_of_le (sub_nonneg.mpr ht1) with h1t0 | h1t_pos
  · have ht_eq : t = 1 := by linarith
    subst ht_eq
    simpa using h1 (phiBar φ x) hx_mem
  · have hle : sSup Sx ≤ (sSup Sz - t * sSup Sy) / (1 - t) := by
      apply csSup_le hSx_ne
      intro u hu
      rw [le_div_iff₀ h1t_pos]
      linarith [h1 u hu]
    have := (le_div_iff₀ h1t_pos).mp hle
    linarith

private lemma stairVtx_mem_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (π : Fin (d * n) → Fin d) (k : ℕ) :
    stairVtx (vtx a) π k ∈ Q a := by
  intro i
  exact subset_convexHull ℝ (Set.range (vtx a i)) ⟨gridPt π k i, rfl⟩

private lemma affine_ip_comb {d n m : ℕ} (α : Fin d → Fin (n + 1) → ℝ) (b : ℝ)
    (w : Fin m → ℝ) (hw1 : ∑ k, w k = 1) (p : Fin m → Fin d → Fin (n + 1) → ℝ) :
    ip α (∑ k, w k • p k) + b = ∑ k, w k * (ip α (p k) + b) := by
  unfold ip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw1, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma alphaPi_valid_on_Q {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (hext : ConcaveExtendable (Q a) (vertQ a) (phiBar φ))
    (hsup : Supermodularity.Monotonicity.SupermodularOn (phiBar φ) (vertQ a))
    {π : Fin (d * n) → Fin d} (hπ : IsMovement π) :
    ∀ s' ∈ Q a, concOn (Q a) (phiBar φ) s' ≤ ip (alphaPi a φ π) s' + bPi a φ π := by
  have hp4 := (proposition_4 hd hn a ha φ hφ hext hsup).2 π hπ
  have h15 := (eq_15_interpolation hd hn a ha φ hφ π hπ).2.1
  set N : ℝ := ((d * n + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  let w0 : Fin (d * n + 1) → ℝ := fun _ => 1 / N
  have hw0_nonneg : ∀ k, 0 ≤ w0 k := fun _ => by positivity
  have hw0_sum : ∑ k : Fin (d * n + 1), w0 k = 1 := by
    simp only [w0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv, one_mul]
    exact mul_inv_cancel₀ hN_pos.ne'
  set x0 : Fin d → Fin (n + 1) → ℝ := ∑ k : Fin (d * n + 1), w0 k • stairVtx (vtx a) π k.val
  have hx0_Q : x0 ∈ Q a := by
    intro i
    have hcvx : Convex ℝ (convexHull ℝ (Set.range (vtx a i))) := convex_convexHull ℝ _
    have hx0_i : x0 i = ∑ k : Fin (d * n + 1), w0 k • stairVtx (vtx a) π k.val i := by
      ext j; simp [x0, Finset.sum_apply]
    rw [hx0_i]
    exact hcvx.sum_mem (fun k _ => hw0_nonneg k) hw0_sum (fun k _ => stairVtx_mem_Q a π k.val i)
  have hx0_eq : concOn (Q a) (phiBar φ) x0 = ip (alphaPi a φ π) x0 + bPi a φ π := by
    rw [hp4 w0 hw0_nonneg hw0_sum, affine_ip_comb _ _ w0 hw0_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [h15 k]
  intro s' hs'
  obtain ⟨μ, hμ1, hμ_comb⟩ := q_affine_staircase_comb hd hn a ha hπ hs'
  set M : ℝ := 1 + ∑ k : Fin (d * n + 1), |μ k|
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ ∑ k : Fin (d * n + 1), |μ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  have hM_pos : 0 < M := by linarith
  set t : ℝ := 1 / (N * M + 1)
  have hNM_pos : 0 < N * M + 1 := by positivity
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    rw [div_le_one hNM_pos]
    nlinarith
  let wp : Fin (d * n + 1) → ℝ := fun k => (1 - t) * w0 k + t * μ k
  have hwp_nonneg : ∀ k, 0 ≤ wp k := by
    intro k
    have hμ_le : |μ k| ≤ M := by
      have : |μ k| ≤ ∑ j : Fin (d * n + 1), |μ j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (μ j)) (Finset.mem_univ k)
      linarith
    have hneg : -M ≤ μ k := neg_le_of_abs_le hμ_le
    dsimp [wp, w0, t]
    have h1 : 1 - 1 / (N * M + 1) = (N * M) / (N * M + 1) := by field_simp; ring
    rw [h1]
    have h2 : N * M / (N * M + 1) * (1 / N) = M / (N * M + 1) := by field_simp
    rw [h2]
    have h3 : M / (N * M + 1) + 1 / (N * M + 1) * μ k = (M + μ k) / (N * M + 1) := by ring
    rw [h3]
    exact div_nonneg (by linarith) hNM_pos.le
  have hwp_sum : ∑ k : Fin (d * n + 1), wp k = 1 := by
    simp only [wp, Finset.sum_add_distrib, ← Finset.mul_sum, hw0_sum, hμ1]
    ring
  have hp_eq : (1 - t) • x0 + t • s' = ∑ k : Fin (d * n + 1), wp k • stairVtx (vtx a) π k.val := by
    rw [← hμ_comb]
    simp only [x0, wp, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hconc_p : concOn (Q a) (phiBar φ) ((1 - t) • x0 + t • s') =
      ip (alphaPi a φ π) ((1 - t) • x0 + t • s') + bPi a φ π := by
    rw [hp_eq, hp4 wp hwp_nonneg hwp_sum, affine_ip_comb _ _ wp hwp_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [h15 k]
  have haff_p : ip (alphaPi a φ π) ((1 - t) • x0 + t • s') + bPi a φ π =
      (1 - t) * (ip (alphaPi a φ π) x0 + bPi a φ π) + t * (ip (alphaPi a φ π) s' + bPi a φ π) := by
    unfold ip
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : ∀ i, ∑ j, alphaPi a φ π i j * ((1 - t) * x0 i j) =
        (1 - t) * ∑ j, alphaPi a φ π i j * x0 i j := fun i => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ∀ i, ∑ j, alphaPi a φ π i j * (t * s' i j) =
        t * ∑ j, alphaPi a φ π i j * s' i j := fun i => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp only [h1, h2, ← Finset.mul_sum]
    ring
  have hccv := concOn_concave_on_Q a hφ hx0_Q hs' ht_pos.le ht_le1
  rw [hconc_p, haff_p, hx0_eq] at hccv
  nlinarith

end Cor1Helpers

open Cor1Helpers in
theorem solution :
    ∃ C : ℕ, ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ a : Fin d → Fin (n + 1) → ℝ, (∀ i, StrictMono (a i)) →
      ∀ φ : (Fin d → ℝ) → ℝ, Continuous φ →
      ConcaveExtendable (Q a) (vertQ a) (phiBar φ) →
      Supermodularity.Monotonicity.SupermodularOn (phiBar φ) (vertQ a) →
      ∀ s ∈ Q a,
        ((alg1Prog a φ s).run 0).2 ≤ C * d * n * (Nat.log 2 d + 1) ∧
        IsTightFacet (Q a) (concOn (Q a) (phiBar φ))
          (fun s' => ip ((alg1Prog a φ s).run 0).1.1 s' + ((alg1Prog a φ s).run 0).1.2) s := by
  refine ⟨40, fun d n hd hn a ha φ hφ hext hsup s hs => ?_⟩
  obtain ⟨π, hπ, hsort, hout, hticks⟩ := alg1Prog_spec hd hn a ha φ s hs
  refine ⟨hticks, ?_⟩
  rw [hout]
  dsimp only
  set h : (Fin d → Fin (n + 1) → ℝ) → ℝ := fun s' => ip (alphaPi a φ π) s' + bPi a φ π
  have hvalid : ∀ s' ∈ Q a, concOn (Q a) (phiBar φ) s' ≤ h s' :=
    alphaPi_valid_on_Q hd hn a ha φ hφ hext hsup hπ
  have hp4 := (proposition_4 hd hn a ha φ hφ hext hsup).2 π hπ
  have h15 := (eq_15_interpolation hd hn a ha φ hφ π hπ).2.1
  have htight_s : concOn (Q a) (phiBar φ) s = h s := by
    have hss : s ∈ stairSimplex (vtx a) π :=
      (sorted_staircase_combination hd hn a ha s hs π hπ hsort).2
    obtain ⟨w, hw0, hw1, hs_eq⟩ := mem_convexHull_range_fin (Nat.succ_pos (d * n)) hss
    dsimp only [h]
    rw [hs_eq, hp4 w hw0 hw1, affine_ip_comb _ _ w hw1]
    apply Finset.sum_congr rfl
    intro k _
    rw [h15 k]
  refine ⟨hvalid, ⟨hs, htight_s⟩, ?_⟩
  set T := {s' ∈ Q a | concOn (Q a) (phiBar φ) s' = h s'}
  have hvs_eq : vectorSpan ℝ T = vectorSpan ℝ (Q a) := by
    apply le_antisymm
    · exact vectorSpan_mono ℝ (fun _ hx => hx.1)
    · have hsub_T : Set.range (fun k : Fin (d * n + 1) => stairVtx (vtx a) π k.val) ⊆ T := by
        rintro _ ⟨k, rfl⟩
        refine ⟨stairVtx_mem_Q a π k.val, ?_⟩
        dsimp only [h]
        have hsingle : stairVtx (vtx a) π k.val =
            ∑ j : Fin (d * n + 1), (if j = k then (1 : ℝ) else 0) • stairVtx (vtx a) π j.val := by
          simp
        rw [hsingle, hp4 (fun j => if j = k then 1 else 0)
          (fun j => by split_ifs <;> norm_num) (by simp)]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hsingle, h15 k]
      have hQ_sub : Q a ⊆ (affineSpan ℝ T : Set _) := by
        intro s' hs'
        obtain ⟨μ, hμ1, hμ_comb⟩ := q_affine_staircase_comb hd hn a ha hπ hs'
        have hmem_span : s' ∈ affineSpan ℝ (Set.range (fun k : Fin (d * n + 1) =>
            stairVtx (vtx a) π k.val)) := by
          rw [← hμ_comb]
          have : ∑ k : Fin (d * n + 1), μ k • stairVtx (vtx a) π k.val =
              Finset.univ.affineCombination ℝ (fun k : Fin (d * n + 1) => stairVtx (vtx a) π k.val) μ := by
            rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1]
          rw [this]
          exact affineCombination_mem_affineSpan hμ1 (fun k : Fin (d * n + 1) => stairVtx (vtx a) π k.val)
        exact affineSpan_mono ℝ hsub_T hmem_span
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      rw [← direction_affineSpan ℝ T]
      exact AffineSubspace.vsub_mem_direction (hQ_sub hx) (hQ_sub hy)
  rw [hvs_eq]
