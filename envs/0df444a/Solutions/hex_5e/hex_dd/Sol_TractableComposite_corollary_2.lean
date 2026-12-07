-- Prove2me | solution 1 for TractableComposite.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T23:32:14.125479+00:00
-- url     : https://prove2.me/submissions/cca78021-e128-4ee7-8539-54f9c6edf33c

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
import Definitions.hex_24.hex_10.Def_TractableComposite_IsJTuple
import Definitions.hex_08.hex_c4.Def_TractableComposite_FJ
import Definitions.hex_58.hex_02.Def_TractableComposite_IsMultilinear
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_e8.hex_d2.Def_TractableComposite_gridPt
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_a1.hex_e6.Def_TractableComposite_Zmap
import Definitions.hex_73.hex_52.Def_TractableComposite_theta
import Definitions.hex_18.hex_56.Def_TractableComposite_alphaPi
import Definitions.hex_e7.hex_fa.Def_TractableComposite_bPi
import Definitions.hex_00.hex_1e.Def_TractableComposite_alg1Prog
import Theorems.hex_11.hex_de.Thm_TractableComposite_eq_15_interpolation
import Theorems.hex_8b.hex_45.Thm_TractableComposite_corollary_1

open TractableComposite

namespace Cor2Helpers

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

/-! ## Section 2: `mergeTwo` and `mergeRange` output specification -/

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
    res.1.Perm (xs ++ ys) ∧ res.1.Pairwise (leKey z) := by
  induction hlen : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys t with
  | h m ih =>
    cases xs with
    | nil =>
      simp only [mergeTwo, sm_bind, sm_tick, sm_pure, List.nil_append]
      exact ⟨List.Perm.refl _, hys⟩
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [mergeTwo, sm_bind, sm_tick, sm_pure, List.append_nil]
        exact ⟨List.Perm.refl _, hxs⟩
      | cons y ys' =>
        simp only [mergeTwo, sm_bind, sm_rle]
        by_cases hcmp : z y.1 y.2 ≤ z x.1 x.2
        · simp only [decide_eq_true hcmp, ↓reduceIte, sm_bind, sm_pure]
          have hxs_pw := List.pairwise_cons.mp hxs
          have hrow' : ∀ a ∈ xs', ∀ b ∈ y :: ys', a.1 < b.1 :=
            fun a ha b hb => hrow a (List.mem_cons_of_mem x ha) b hb
          have hsub := ih (xs'.length + (y :: ys').length) (by simp at hlen ⊢; omega)
            xs' (y :: ys') hxs_pw.2 hys hrow' (t + 1) rfl
          rcases hsub with ⟨hperm, hpw⟩
          refine ⟨hperm.cons x, ?_⟩
          rw [List.pairwise_cons]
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
          rcases hsub with ⟨hperm, hpw⟩
          refine ⟨(hperm.cons y).trans List.perm_middle.symm, ?_⟩
          rw [List.pairwise_cons]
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

private lemma mergeRange_spec {d n : ℕ}
    (z : Fin d → Fin (n + 1) → ℝ)
    (hz : ∀ i (j₁ j₂ : Fin (n + 1)), 1 ≤ j₁.val → j₁ ≤ j₂ → z i j₂ ≤ z i j₁) :
    ∀ len, 1 ≤ len → ∀ lo, lo + len ≤ d → ∀ t,
      let res := (mergeRange z lo len).run t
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
      rw [row_loop_spec]
      simp only [List.append_nil]
      refine ⟨by simp, ?_, ?_, ?_⟩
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
    · simp only [dif_neg hle1, sm_bind]
      set len₁ := len / 2
      set len₂ := len - len / 2
      have h1 := ih len₁ (by omega) (by omega) lo (by omega) t
      set res₁ := (mergeRange z lo len₁).run t
      have h2 := ih len₂ (by omega) (by omega) (lo + len₁) (by omega) res₁.2
      set res₂ := (mergeRange z (lo + len₁) len₂).run res₁.2
      have hrow : ∀ x ∈ res₁.1, ∀ y ∈ res₂.1, x.1 < y.1 := by
        intro x hx y hy
        have hx' := (h1.2.2.1 x).mp hx
        have hy' := (h2.2.2.1 y).mp hy
        exact Fin.lt_def.mpr (by omega)
      have hm := mergeTwo_spec z res₁.1 res₂.1 h1.2.2.2 h2.2.2.2 hrow res₂.2
      refine ⟨?_, ?_, ?_, hm.2⟩
      · rw [hm.1.length_eq, List.length_append, h1.1, h2.1]
        have : len₁ + len₂ = len := by omega
        nlinarith
      · rw [hm.1.nodup_iff, List.nodup_append]
        refine ⟨h1.2.1, h2.2.1, ?_⟩
        intro a ha b hb hab
        subst hab
        exact (hrow a ha a hb).ne rfl
      · intro p
        rw [hm.1.mem_iff, List.mem_append, h1.2.2.1 p, h2.2.2.1 p]
        dsimp only [len₁, len₂]; omega

/-! ## Section 3: `FJ`, `Q`, and `Zmap` properties -/

private lemma FJ_subset_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) : FJ a J ⊆ Q a := by
  intro s hs i
  exact convexHull_mono (Set.image_subset_range (vtx a i) (J i : Set (Fin (n + 1)))) (hs i)

private lemma fj_row_convex_comb {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    {J : Fin d → Finset (Fin (n + 1))} {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) (i : Fin d) :
    ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ k, k ∉ J i → w k = 0) ∧ s i = ∑ k, w k • vtx a i k := by
  classical
  have hi := hs i
  rw [convexHull_eq] at hi
  obtain ⟨ι, t, w', z', hw', hsum', hz', hcm⟩ := hi
  let f : ι → Fin (n + 1) := fun idx =>
    if h : idx ∈ t then Classical.choose (hz' idx h) else 0
  have hf_mem : ∀ idx ∈ t, f idx ∈ J i ∧ vtx a i (f idx) = z' idx := by
    intro idx hidx
    dsimp [f]
    rw [dif_pos hidx]
    exact Classical.choose_spec (hz' idx hidx)
  let W : Fin (n + 1) → ℝ := fun k => ∑ idx ∈ t.filter (fun idx => f idx = k), w' idx
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Finset.sum_nonneg fun idx hidx => hw' idx (Finset.mem_filter.mp hidx).1
  · dsimp [W]
    rw [Finset.sum_fiberwise_of_maps_to (s := t) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    exact hsum'
  · intro k hk
    dsimp [W]
    apply Finset.sum_eq_zero
    intro idx hidx
    have h1 := Finset.mem_filter.mp hidx
    exfalso
    exact hk (h1.2 ▸ (hf_mem idx h1.1).1)
  · rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hsum']
    have hterm : ∀ idx ∈ t, w' idx • z' idx = w' idx • vtx a i (f idx) := by
      intro idx hidx
      rw [(hf_mem idx hidx).2]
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

private lemma fj_col_zero {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    {J : Fin d → Finset (Fin (n + 1))} {s : Fin d → Fin (n + 1) → ℝ}
    (hs : s ∈ FJ a J) (i : Fin d) : s i 0 = a i 0 := by
  obtain ⟨w, _, hw1, _, hsi⟩ := fj_row_convex_comb hs i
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

private lemma zmap_antitone_on_FJ {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    (ha : ∀ i, StrictMono (a i)) {J : Fin d → Finset (Fin (n + 1))}
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) :
    ∀ i (j₁ j₂ : Fin (n + 1)), 1 ≤ j₁.val → j₁ ≤ j₂ → Zmap a s i j₂ ≤ Zmap a s i j₁ := by
  intro i j₁ j₂ hj₁ hle
  obtain ⟨w, hw0, _, _, hsi⟩ := fj_row_convex_comb hs i
  have hj₂ : 1 ≤ j₂.val := le_trans hj₁ hle
  rw [zmap_eq_tail_sum ha i hsi hj₁, zmap_eq_tail_sum ha i hsi hj₂]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_trans hle hk
  · intro k _ _; exact hw0 k

private lemma zmap_bounds_on_FJ {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    (ha : ∀ i, StrictMono (a i)) {J : Fin d → Finset (Fin (n + 1))}
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J) (i : Fin d)
    {j : Fin (n + 1)} (hj : 1 ≤ j.val) :
    0 ≤ Zmap a s i j ∧ Zmap a s i j ≤ 1 := by
  obtain ⟨w, hw0, hw1, _, hsi⟩ := fj_row_convex_comb hs i
  rw [zmap_eq_tail_sum ha i hsi hj]
  refine ⟨Finset.sum_nonneg fun k _ => hw0 k, ?_⟩
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), w k
      ≤ ∑ k : Fin (n + 1), w k := Finset.sum_le_univ_sum_of_nonneg hw0
    _ = 1 := hw1

private lemma zmap_eq_succ_of_not_mem_J {d n : ℕ} {a : Fin d → Fin (n + 1) → ℝ}
    (ha : ∀ i, StrictMono (a i)) {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J)
    {s' : Fin d → Fin (n + 1) → ℝ} (hs' : s' ∈ FJ a J)
    (i : Fin d) {j : Fin (n + 1)} (hj : j ∉ J i) :
    1 ≤ j.val ∧ j.val < n ∧
      Zmap a s' i j = Zmap a s' i ⟨j.val + 1, by
        have hlast : j ≠ Fin.last n := fun h => hj (h ▸ (hJ i).2)
        have : j.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega⟩ := by
  have hj0 : j ≠ 0 := fun h => hj (h ▸ (hJ i).1)
  have hjlast : j ≠ Fin.last n := fun h => hj (h ▸ (hJ i).2)
  have hj1 : 1 ≤ j.val := by
    have : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
    omega
  have hjn : j.val < n := by
    have : j.val ≠ n := fun hv => hjlast (Fin.ext hv)
    omega
  refine ⟨hj1, hjn, ?_⟩
  obtain ⟨w, _, _, hw_zero, hsi⟩ := fj_row_convex_comb hs' i
  set j1 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  rw [zmap_eq_tail_sum ha i hsi hj1, zmap_eq_tail_sum ha i hsi (by simp [j1])]
  have hset : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
      insert j (Finset.univ.filter (fun k : Fin (n + 1) => j1 ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j1]
    constructor
    · intro hjk
      by_cases hkj : k = j
      · exact Or.inl hkj
      · refine Or.inr (Fin.le_iff_val_le_val.mpr ?_)
        have h1 : j.val ≤ k.val := hjk
        have h2 : k.val ≠ j.val := fun hv => hkj (Fin.ext hv)
        simp; omega
    · rintro (rfl | hjk)
      · exact le_refl _
      · exact Fin.le_iff_val_le_val.mpr (by have : j.val + 1 ≤ k.val := hjk; omega)
  have hnotmem : j ∉ Finset.univ.filter (fun k : Fin (n + 1) => j1 ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j1]
    intro hle
    have : j.val + 1 ≤ j.val := hle
    omega
  rw [hset, Finset.sum_insert hnotmem, hw_zero j hj, zero_add]

/-! ## Section 4: Grid points, movement properties, and `alg1Prog` output -/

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
    gridPt π 0 i = 0 := by ext; simp [gridPt]

private lemma gridPt_last {d n : ℕ} {π : Fin (d * n) → Fin d} (hπ : IsMovement π) (i : Fin d) :
    gridPt π (d * n) i = Fin.last n := by
  ext
  rw [gridPt_val_eq hπ]
  have : Finset.univ.filter (fun t : Fin (d * n) => t.val < d * n ∧ π t = i) =
      Finset.univ.filter (fun t : Fin (d * n) => π t = i) := by ext t; simp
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
  · rintro ⟨hs, hpi⟩; exact ⟨by omega, hpi⟩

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
  rw [hset, Finset.card_insert_of_notMem]; simp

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
    have hq1 : 1 ≤ q.2.val := (hmem q).mp (List.get_mem ..)
    rcases hkey with hzlt | ⟨_, hrow_lt | ⟨_, hcol_lt⟩⟩
    · by_contra hge
      have := hz p.1 q.2 p.2 hq1 (not_lt.mp hge)
      rw [← hsame] at hzlt; linarith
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
      · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmem _).mp (List.get_mem ..)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        exact hget_inj (Prod.ext (ht₁.trans ht₂.symm) heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((hmem (i, j)).mpr hj)
        have hget_cast : order.get ((idx.cast hlen).cast hlen.symm) = (i, j) := by
          simpa using hidx
        refine ⟨idx.cast hlen, ?_, by rw [hget_cast]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (order.get ((idx.cast hlen).cast hlen.symm)).1 = i
        rw [hget_cast]
    rw [hbij]
    have hcard : (Finset.univ.filter (fun j : Fin (n + 1) => 1 ≤ j.val)).card =
        (Finset.univ.erase (0 : Fin (n + 1))).card := by
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor <;> intro h
      · intro h0; subst h0; simp at h
      · have : j.val ≠ 0 := fun hv => h (Fin.ext hv); omega
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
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
        · have htk : t = k := Fin.ext hEq; subst htk; exact le_refl _
        · exact (hle_col (Fin.lt_def.mpr hLt) ht.2).le
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        exact hget_inj (Prod.ext (ht₁.2.trans ht₂.2.symm) heq)
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((hmem (π k, j')).mpr hj'.1)
        set t : Fin (d * n) := idx.cast hlen
        have ht_eq : order.get (t.cast hlen.symm) = (π k, j') := by simpa [t] using hidx
        have hpi_t : π t = π k := by
          change (order.get (t.cast hlen.symm)).1 = π k; rw [ht_eq]
        refine ⟨t, ?_, by rw [ht_eq]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hpi_t⟩
        by_contra hge
        have hcol_lt := hle_col (Fin.lt_def.mpr (by omega : k.val < t.val)) hpi_t.symm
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
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hm'.1, hm'.2⟩
    rw [hcard, Nat.card_Icc]; omega
  refine ⟨hπ, hgrid, ?_⟩
  intro k k' hle
  rw [hgrid k, hgrid k']
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact leKey_z_ge (List.pairwise_iff_get.mp hpw (k.cast hlen.symm) (k'.cast hlen.symm) hlt)

private lemma z_inner_loop_spec {d n : ℕ} (a s : Fin d → Fin (n + 1) → ℝ) (i : Fin d)
    (js : List (Fin (n + 1))) (z0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    ∀ i' j', ((forIn js z0 fun (j : Fin (n + 1)) (z : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      if h : j.val = 0 then
        pure (ForInStep.yield z)
      else do
        let num ← rsub (s i j) (s i ⟨j.val - 1, by omega⟩)
        let den ← rsub (a i j) (a i ⟨j.val - 1, by omega⟩)
        let q ← LNTopology.Hermetization.rdiv num den
        pure (ForInStep.yield (Function.update z i (Function.update (z i) j q)))).run t).1 i' j' =
      if i' = i ∧ j' ∈ js ∧ j'.val ≠ 0 then Zmap a s i j' else z0 i' j' := by
  induction js generalizing z0 t with
  | nil => intro i' j'; rw [sm_forIn_nil]; simp
  | cons j js ih =>
    intro i' j'
    simp only [sm_forIn_cons, sm_bind, sm_tick]
    by_cases hj : j.val = 0
    · simp only [dif_pos hj, sm_pure]
      rw [ih z0 (t + 1) i' j']
      by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
      · rw [if_neg hcond]
        have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
          rintro ⟨rfl, hm, hne⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hne hj
          · exact hcond ⟨rfl, hm', hne⟩
        rw [if_neg hnot]
    · simp only [dif_neg hj, sm_bind, sm_rsub, sm_rdiv, sm_pure]
      set q := (s i j - s i ⟨j.val - 1, by omega⟩) / (a i j - a i ⟨j.val - 1, by omega⟩)
      have hq : q = Zmap a s i j := by unfold Zmap; rw [dif_neg hj]
      set z1 := Function.update z0 i (Function.update (z0 i) j q)
      rw [ih z1 (t + 1 + 1 + 1 + 1) i' j']
      by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
      · rw [if_neg hcond]
        by_cases hcur : i' = i ∧ j' = j
        · rcases hcur with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, List.mem_cons_self .., hj⟩]; simp [z1, hq]
        · have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
            rintro ⟨rfl, hm, hne⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hcur ⟨rfl, rfl⟩
            · exact hcond ⟨rfl, hm', hne⟩
          rw [if_neg hnot]; dsimp [z1]
          by_cases hi' : i' = i
          · subst hi'; simp [Function.update, show j' ≠ j from fun h => hcur ⟨rfl, h⟩]
          · simp [Function.update, hi']

private lemma z_outer_loop_spec {d n : ℕ} (a s : Fin d → Fin (n + 1) → ℝ)
    (is : List (Fin d)) (z0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    ∀ i' j', ((forIn is z0 fun (i : Fin d) (z : Fin d → Fin (n + 1) → ℝ) => do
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
      pure (ForInStep.yield z)).run t).1 i' j' =
      if i' ∈ is ∧ j'.val ≠ 0 then Zmap a s i' j' else z0 i' j' := by
  induction is generalizing z0 t with
  | nil => intro i' j'; rw [sm_forIn_nil]; simp
  | cons i is ih =>
    intro i' j'
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    rw [ih, z_inner_loop_spec]
    by_cases hmem : i' ∈ is ∧ j'.val ≠ 0
    · rw [if_pos hmem, if_pos ⟨List.mem_cons_of_mem i hmem.1, hmem.2⟩]
    · rw [if_neg hmem]
      by_cases hi' : i' = i ∧ j'.val ≠ 0
      · rw [if_pos ⟨hi'.1, List.mem_finRange j', hi'.2⟩,
            if_pos ⟨hi'.1 ▸ List.mem_cons_self .., hi'.2⟩, hi'.1]
      · have h1 : ¬ (i' = i ∧ j' ∈ List.finRange (n + 1) ∧ j'.val ≠ 0) := fun h => hi' ⟨h.1, h.2.2⟩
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
    ∀ i (j : Fin (n + 1)), 1 ≤ j.val →
      ((forIn (order.drop k)
        (gridPt π k, φ (fun i' => a i' (gridPt π k i')), θ0)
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
          pure (ForInStep.yield (g', φCur, θ'))).run t).1.2.2 i j = theta a φ π i j := by
  induction hrem : d * n - k generalizing k θ0 t with
  | zero =>
    have hkeq : k = d * n := by omega
    subst hkeq
    have hdrop : order.drop (d * n) = [] := by rw [List.drop_eq_nil_iff, hlen]
    rw [hdrop]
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
    have hjo_lt : (gridPt π k i).val < n := by rw [hi_eq]; exact gridPt_lt_n_of_step hπ kf
    set jn : Fin (n + 1) := ⟨min ((gridPt π k i).val + 1) n, by omega⟩
    have hjn_val : jn.val = (gridPt π k i).val + 1 := Nat.min_eq_left (by omega)
    have hjn_eq : jn = gridPt π (k + 1) i := by
      ext; rw [hjn_val, hi_eq]; exact (gridPt_succ_eq hπ kf).symm
    have hg'_eq : Function.update (gridPt π k) i jn = gridPt π (k + 1) := by
      funext i'
      by_cases h : i' = i
      · subst h; simp [Function.update, hjn_eq]
      · simp only [Function.update, dif_neg h]; rw [hi_eq] at h
        exact (gridPt_succ_ne hπ kf h).symm
    set q := (φ (fun i' => a i' (Function.update (gridPt π k) i jn i')) -
        φ (fun i' => a i' (gridPt π k i'))) / (a i jn - a i (gridPt π k i))
    have hq_eq : q = theta a φ π i jn := by
      unfold theta
      have hsInf : sInf {m : ℕ | jn.val ≤ (gridPt π m i).val} = k + 1 := by
        rw [hjn_eq, hi_eq]; exact sInf_gridPt_eq hπ kf
      dsimp only [q]; rw [hsInf, hg'_eq]
      have hjm : (⟨jn.val - 1, by omega⟩ : Fin (n + 1)) = gridPt π k i := by ext; simp [hjn_val]
      simp [hjm]
    set θ1 := Function.update θ0 i (Function.update (θ0 i) jn q)
    have hθ1 : ∀ i' (j' : Fin (n + 1)), 1 ≤ j'.val → j'.val ≤ (gridPt π (k + 1) i').val →
        θ1 i' j' = theta a φ π i' j' := by
      intro i' j' hj'1 hj'le
      by_cases h : i' = i
      · subst h; rw [← hjn_eq] at hj'le
        by_cases hj' : j' = jn
        · subst hj'; simp [θ1, hq_eq]
        · have hj'lt : j'.val ≤ (gridPt π k i).val := by
            have : j'.val ≠ jn.val := fun hv => hj' (Fin.ext hv); omega
          simp only [θ1, Function.update, ↓reduceDIte, dif_neg hj']
          exact hθ0 i j' hj'1 hj'lt
      · rw [gridPt_succ_ne hπ kf (hi_eq ▸ h)] at hj'le
        simp only [θ1, Function.update, dif_neg h]
        exact hθ0 i' j' hj'1 hj'le
    have hst_eq : (Function.update (gridPt π k) i jn,
        φ (fun i' => a i' (Function.update (gridPt π k) i jn i')), θ1) =
        (gridPt π (k + 1), φ (fun i' => a i' (gridPt π (k + 1) i')), θ1) := by simp [hg'_eq]
    rw [hst_eq]
    exact ih (k + 1) (by omega) θ1 hθ1 (t + 1 + 1 + 1 + 1 + 1) (by omega)

private lemma alpha_inner_loop_spec {d n : ℕ} (θ : Fin d → Fin (n + 1) → ℝ) (i : Fin d)
    (js : List (Fin (n + 1))) (α0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    ∀ i' j', ((forIn js α0 fun (j : Fin (n + 1)) (α : Fin d → Fin (n + 1) → ℝ) => do
      LNTopology.Hermetization.tick 1
      if j.val = 0 then
        pure (ForInStep.yield α)
      else if h : j.val < n then do
        let v ← rsub (θ i j) (θ i ⟨j.val + 1, by omega⟩)
        pure (ForInStep.yield (Function.update α i (Function.update (α i) j v)))
      else
        pure (ForInStep.yield (Function.update α i (Function.update (α i) j (θ i j))))).run t).1 i' j' =
      if i' = i ∧ j' ∈ js ∧ j'.val ≠ 0 then
        (if h : j'.val < n then θ i j' - θ i ⟨j'.val + 1, by omega⟩ else θ i j')
      else α0 i' j' := by
  induction js generalizing α0 t with
  | nil => intro i' j'; rw [sm_forIn_nil]; simp
  | cons j js ih =>
    intro i' j'
    simp only [sm_forIn_cons, sm_bind, sm_tick]
    by_cases hj0 : j.val = 0
    · simp only [if_pos hj0, sm_pure]
      rw [ih α0 (t + 1) i' j']
      by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
      · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
      · rw [if_neg hcond]
        have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
          rintro ⟨rfl, hm, hne⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hne hj0
          · exact hcond ⟨rfl, hm', hne⟩
        rw [if_neg hnot]
    · simp only [if_neg hj0]
      by_cases hjn : j.val < n
      · simp only [dif_pos hjn, sm_bind, sm_rsub, sm_pure]
        set α1 := Function.update α0 i (Function.update (α0 i) j (θ i j - θ i ⟨j.val + 1, by omega⟩))
        rw [ih α1 (t + 1 + 1) i' j']
        by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
        · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
        · rw [if_neg hcond]
          by_cases hcur : i' = i ∧ j' = j
          · rcases hcur with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, List.mem_cons_self .., hj0⟩, dif_pos hjn]; simp [α1]
          · have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
              rintro ⟨rfl, hm, hne⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hcur ⟨rfl, rfl⟩
              · exact hcond ⟨rfl, hm', hne⟩
            rw [if_neg hnot]; dsimp [α1]
            by_cases hi' : i' = i
            · subst hi'; simp [Function.update, show j' ≠ j from fun h => hcur ⟨rfl, h⟩]
            · simp [Function.update, hi']
      · simp only [dif_neg hjn, sm_pure]
        set α1 := Function.update α0 i (Function.update (α0 i) j (θ i j))
        rw [ih α1 (t + 1) i' j']
        by_cases hcond : i' = i ∧ j' ∈ js ∧ j'.val ≠ 0
        · rw [if_pos hcond, if_pos ⟨hcond.1, List.mem_cons_of_mem j hcond.2.1, hcond.2.2⟩]
        · rw [if_neg hcond]
          by_cases hcur : i' = i ∧ j' = j
          · rcases hcur with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, List.mem_cons_self .., hj0⟩, dif_neg hjn]; simp [α1]
          · have hnot : ¬ (i' = i ∧ j' ∈ j :: js ∧ j'.val ≠ 0) := by
              rintro ⟨rfl, hm, hne⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hcur ⟨rfl, rfl⟩
              · exact hcond ⟨rfl, hm', hne⟩
            rw [if_neg hnot]; dsimp [α1]
            by_cases hi' : i' = i
            · subst hi'; simp [Function.update, show j' ≠ j from fun h => hcur ⟨rfl, h⟩]
            · simp [Function.update, hi']

private lemma alpha_outer_loop_spec {d n : ℕ} (θ : Fin d → Fin (n + 1) → ℝ)
    (is : List (Fin d)) (α0 : Fin d → Fin (n + 1) → ℝ) (t : ℕ) :
    ∀ i' j', ((forIn is α0 fun (i : Fin d) (α : Fin d → Fin (n + 1) → ℝ) => do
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
      pure (ForInStep.yield α)).run t).1 i' j' =
      if i' ∈ is ∧ j'.val ≠ 0 then
        (if h : j'.val < n then θ i' j' - θ i' ⟨j'.val + 1, by omega⟩ else θ i' j')
      else α0 i' j' := by
  induction is generalizing α0 t with
  | nil => intro i' j'; rw [sm_forIn_nil]; simp
  | cons i is ih =>
    intro i' j'
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    rw [ih, alpha_inner_loop_spec]
    by_cases hmem : i' ∈ is ∧ j'.val ≠ 0
    · rw [if_pos hmem, if_pos ⟨List.mem_cons_of_mem i hmem.1, hmem.2⟩]
    · rw [if_neg hmem]
      by_cases hi' : i' = i ∧ j'.val ≠ 0
      · rw [if_pos ⟨hi'.1, List.mem_finRange j', hi'.2⟩,
            if_pos ⟨hi'.1 ▸ List.mem_cons_self .., hi'.2⟩, hi'.1]
      · have h1 : ¬ (i' = i ∧ j' ∈ List.finRange (n + 1) ∧ j'.val ≠ 0) := fun h => hi' ⟨h.1, h.2.2⟩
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
  | nil => rw [sm_forIn_nil]; simp
  | cons j js ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_rmul, sm_radd, sm_pure]
    rw [ih]
    refine Prod.ext ?_ (by simp only [List.length_cons]; omega)
    simp only [List.map_cons, List.sum_cons]; ring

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
  | nil => rw [sm_forIn_nil]; simp
  | cons i is ih =>
    simp only [sm_forIn_cons, sm_bind, sm_tick, sm_pure]
    rw [b_inner_loop_spec, ih]
    refine Prod.ext ?_ ?_
    · rw [← Fin.sum_univ_def]; simp only [List.map_cons, List.sum_cons]; ring
    · simp only [List.length_finRange, List.length_cons]; ring

private lemma alg1Prog_order_spec {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    (φ : (Fin d → ℝ) → ℝ) {J : Fin d → Finset (Fin (n + 1))}
    (s : Fin d → Fin (n + 1) → ℝ) (hs : s ∈ FJ a J) :
    ∃ (order : List (Fin d × Fin (n + 1))) (hlen : order.length = d * n),
      let π : Fin (d * n) → Fin d := fun k => (order.get (k.cast hlen.symm)).1
      order.Nodup ∧
      (∀ p : Fin d × Fin (n + 1), p ∈ order ↔ 1 ≤ p.2.val) ∧
      order.Pairwise (leKey (Zmap a s)) ∧
      IsMovement π ∧
      (∀ k : Fin (d * n), gridPt π (k.val + 1) (π k) = (order.get (k.cast hlen.symm)).2) ∧
      (∀ k k' : Fin (d * n), k ≤ k' →
        Zmap a s (π k') (gridPt π (k'.val + 1) (π k')) ≤
          Zmap a s (π k) (gridPt π (k.val + 1) (π k))) ∧
      ((alg1Prog a φ s).run 0).1 = (alphaPi a φ π, bPi a φ π) := by
  have hz_anti := zmap_antitone_on_FJ ha hs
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
  set z_res := zProg.run 0
  have hz_eq : z_res.1 = Zmap a s := by
    funext i j
    rw [z_outer_loop_spec]
    by_cases hj : j.val = 0
    · rw [if_neg (fun h => h.2 hj)]; unfold Zmap; rw [dif_pos hj]
    · rw [if_pos ⟨List.mem_finRange i, hj⟩]
  have hm_spec := mergeRange_spec (Zmap a s) hz_anti d hd 0 (by omega) z_res.2
  set m_res := (mergeRange (Zmap a s) 0 d).run z_res.2
  have hm_mem : ∀ p : Fin d × Fin (n + 1), p ∈ m_res.1 ↔ 1 ≤ p.2.val := by
    intro p; rw [hm_spec.2.2.1 p]
    exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, by simp, h⟩⟩
  have hord := order_movement_props hz_anti hm_spec.1 hm_spec.2.1 hm_mem hm_spec.2.2.2
  set π : Fin (d * n) → Fin d := fun k => (m_res.1.get (k.cast hm_spec.1.symm)).1
  rcases hord with ⟨hπ, hgrid, hsort⟩
  have hwalk := walk_loop_spec a φ hm_spec.1 π hπ (fun _ => rfl) 0 (Nat.zero_le _)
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
  have hwalk' : ∀ i (j : Fin (n + 1)), 1 ≤ j.val → w_res.1.2.2 i j = theta a φ π i j := by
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
    rw [heq_w]; exact hwalk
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
  set α_res := (alphaProg w_res.1.2.2).run w_res.2
  have hα_eq : α_res.1 = alphaPi a φ π := by
    funext i j
    rw [alpha_outer_loop_spec]
    unfold alphaPi
    by_cases hj0 : j.val = 0
    · rw [if_neg (fun h => h.2 hj0), if_pos hj0]
    · rw [if_pos ⟨List.mem_finRange i, hj0⟩, if_neg hj0]
      have hj1 : 1 ≤ j.val := by omega
      by_cases hjn : j.val < n
      · rw [dif_pos hjn, dif_pos hjn, hwalk' i j hj1, hwalk' i ⟨j.val + 1, by omega⟩ (by simp)]
      · rw [dif_neg hjn, dif_neg hjn, hwalk' i j hj1]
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
    rw [halg_eq, sm_bind]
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
    rw [sm_bind]; dsimp only [bProg]
    rw [b_outer_loop_spec, sm_bind, sm_rsub, sm_pure]
  refine ⟨m_res.1, hm_spec.1, hm_spec.2.1, hm_mem, hm_spec.2.2.2, hπ, hgrid, hsort, ?_⟩
  rw [hrun]; dsimp only
  refine Prod.ext hα_eq ?_
  dsimp only
  rw [hα_eq, zero_add]
  unfold bPi ip
  congr 1
  rw [← Fin.sum_univ_def]
  change ∑ i : Fin d, ∑ j : Fin (n + 1), alphaPi a φ π i j * a i 0 =
    ∑ i : Fin d, ∑ j : Fin (n + 1), alphaPi a φ π i j * stairVtx (vtx a) π 0 i j
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [stairVtx, gridPt_zero, vtx, min_eq_right (Fin.zero_le j)]

/-! ## Section 5: Tie-breaking adjacency for `j ∉ J i` -/

private lemma adjacent_moves_outside_J {d n : ℕ}
    {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J)
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J)
    {order : List (Fin d × Fin (n + 1))} (hlen : order.length = d * n)
    (hmem : ∀ p : Fin d × Fin (n + 1), p ∈ order ↔ 1 ≤ p.2.val)
    (hpw : order.Pairwise (leKey (Zmap a s)))
    (i : Fin d) {j : Fin (n + 1)} (hj : j ∉ J i) :
    ∃ (k₁ k₂ : Fin (d * n)),
      k₂.val = k₁.val + 1 ∧
      order.get (k₁.cast hlen.symm) = (i, j) ∧
      order.get (k₂.cast hlen.symm) = (i, ⟨j.val + 1, by
        have := (zmap_eq_succ_of_not_mem_J ha hJ hs i hj).2.1; omega⟩) := by
  obtain ⟨hj1, hjn, hz_eq⟩ := zmap_eq_succ_of_not_mem_J ha hJ hs i hj
  set j1 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  obtain ⟨idx₁, hidx₁⟩ := List.mem_iff_get.mp ((hmem (i, j)).mpr hj1)
  obtain ⟨idx₂, hidx₂⟩ := List.mem_iff_get.mp ((hmem (i, j1)).mpr (by simp [j1]))
  set k₁ : Fin (d * n) := idx₁.cast hlen
  set k₂ : Fin (d * n) := idx₂.cast hlen
  have hk₁ : order.get (k₁.cast hlen.symm) = (i, j) := by simpa [k₁] using hidx₁
  have hk₂ : order.get (k₂.cast hlen.symm) = (i, j1) := by simpa [k₂] using hidx₂
  have hlt12 : k₁ < k₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · rw [heq, hk₁] at hk₂
      have := congrArg (fun p : Fin d × Fin (n + 1) => p.2.val) hk₂
      simp [j1] at this
    · have hkey := List.pairwise_iff_get.mp hpw (k₂.cast hlen.symm) (k₁.cast hlen.symm) hgt
      rw [hk₂, hk₁] at hkey
      rcases hkey with hlt | ⟨_, hrow | ⟨_, hcol⟩⟩
      · linarith
      · exact lt_irrefl i hrow
      · have : j.val + 1 < j.val := hcol; omega
  have hsucc : k₂.val = k₁.val + 1 := by
    by_contra hne
    have hlt_mid : k₁.val + 1 < k₂.val := by
      have : k₁.val < k₂.val := hlt12; omega
    set km : Fin (d * n) := ⟨k₁.val + 1, by omega⟩
    have h1m : k₁ < km := Fin.lt_def.mpr (by simp [km])
    have hm2 : km < k₂ := Fin.lt_def.mpr (by simp [km]; omega)
    have hkey1 := List.pairwise_iff_get.mp hpw (k₁.cast hlen.symm) (km.cast hlen.symm) h1m
    have hkey2 := List.pairwise_iff_get.mp hpw (km.cast hlen.symm) (k₂.cast hlen.symm) hm2
    rw [hk₁] at hkey1
    rw [hk₂] at hkey2
    set p := order.get (km.cast hlen.symm)
    have hz1 : Zmap a s p.1 p.2 ≤ Zmap a s i j := leKey_z_ge hkey1
    have hz2 : Zmap a s i j1 ≤ Zmap a s p.1 p.2 := leKey_z_ge hkey2
    have hzp : Zmap a s p.1 p.2 = Zmap a s i j := by linarith
    rcases hkey1 with hlt | ⟨_, hrow1 | ⟨heq1, hcol1⟩⟩
    · linarith
    · rcases hkey2 with hlt' | ⟨_, hrow2 | ⟨heq2, _⟩⟩
      · linarith
      · exact lt_asymm hrow1 hrow2
      · rw [heq2] at hrow1; exact lt_irrefl i hrow1
    · rcases hkey2 with hlt' | ⟨_, hrow2 | ⟨_, hcol2⟩⟩
      · linarith
      · rw [← heq1] at hrow2; exact lt_irrefl i hrow2
      · have h1 : j.val < p.2.val := hcol1
        have h2 : p.2.val < j.val + 1 := hcol2
        omega
  exact ⟨k₁, k₂, hsucc, hk₁, hk₂⟩

private lemma multilinear_alphaPi_zero {d n : ℕ}
    {a : Fin d → Fin (n + 1) → ℝ} (ha : ∀ i, StrictMono (a i))
    {φ : (Fin d → ℝ) → ℝ} (hml : IsMultilinear φ)
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J)
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J)
    {order : List (Fin d × Fin (n + 1))} (hlen : order.length = d * n)
    (hmem : ∀ p : Fin d × Fin (n + 1), p ∈ order ↔ 1 ≤ p.2.val)
    (hpw : order.Pairwise (leKey (Zmap a s)))
    {π : Fin (d * n) → Fin d} (hπ_def : ∀ k : Fin (d * n), π k = (order.get (k.cast hlen.symm)).1)
    (hπ : IsMovement π)
    (hgrid : ∀ k : Fin (d * n), gridPt π (k.val + 1) (π k) = (order.get (k.cast hlen.symm)).2)
    (i : Fin d) {j : Fin (n + 1)} (hj : j ∉ J i) :
    alphaPi a φ π i j = 0 := by
  obtain ⟨hj1, hjn, _⟩ := zmap_eq_succ_of_not_mem_J ha hJ hs i hj
  obtain ⟨k₁, k₂, hk_succ, hk₁, hk₂⟩ := adjacent_moves_outside_J ha hJ hs hlen hmem hpw i hj
  set j1 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  set jm : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  have hpi1 : π k₁ = i := by rw [hπ_def k₁, hk₁]
  have hpi2 : π k₂ = i := by rw [hπ_def k₂, hk₂]
  have hg1 : gridPt π (k₁.val + 1) i = j := by
    have := hgrid k₁; rw [hpi1, hk₁] at this; exact this
  have hg2 : gridPt π (k₂.val + 1) i = j1 := by
    have := hgrid k₂; rw [hpi2, hk₂] at this; exact this
  have hg0 : gridPt π k₁.val i = jm := by
    ext
    have hs1 := gridPt_succ_eq hπ k₁
    rw [hpi1, hg1] at hs1
    simp [jm]; omega
  have hsInf1 : sInf {k : ℕ | j.val ≤ (gridPt π k i).val} = k₁.val + 1 := by
    have := sInf_gridPt_eq hπ k₁
    rwa [hpi1, hg1] at this
  have hsInf2 : sInf {k : ℕ | j1.val ≤ (gridPt π k i).val} = k₂.val + 1 := by
    have := sInf_gridPt_eq hπ k₂
    rwa [hpi2, hg2] at this
  set x : Fin d → ℝ := fun i' => a i' (gridPt π (k₁.val + 1) i')
  obtain ⟨c₀, c₁, hc⟩ := hml i x
  have hx0 : (fun i' => a i' (gridPt π k₁.val i')) = Function.update x i (a i jm) := by
    funext i'
    by_cases hi' : i' = i
    · subst hi'; simp [Function.update, hg0]
    · simp only [Function.update, dif_neg hi', x]
      rw [gridPt_succ_ne hπ k₁ (hpi1.symm ▸ hi')]
  have hx1 : (fun i' => a i' (gridPt π (k₁.val + 1) i')) = Function.update x i (a i j) := by
    funext i'
    by_cases hi' : i' = i
    · subst hi'; simp [Function.update, hg1]
    · simp [Function.update, hi', x]
  have hx2 : (fun i' => a i' (gridPt π (k₂.val + 1) i')) = Function.update x i (a i j1) := by
    funext i'
    by_cases hi' : i' = i
    · subst hi'; simp [Function.update, hg2]
    · simp only [Function.update, dif_neg hi', x]
      rw [gridPt_succ_ne hπ k₂ (hpi2.symm ▸ hi'), hk_succ]
  have hden1 : a i j - a i jm ≠ 0 := (sub_pos.mpr (ha i (Fin.lt_def.mpr (by dsimp [jm]; omega)))).ne'
  have hden2 : a i j1 - a i j ≠ 0 := (sub_pos.mpr (ha i (Fin.lt_def.mpr (by dsimp [j1]; omega)))).ne'
  have hθ1 : theta a φ π i j = c₁ := by
    unfold theta
    dsimp only
    rw [hsInf1]
    have hsub1 : k₁.val + 1 - 1 = k₁.val := by omega
    rw [hsub1, hx1, hx0, hc (a i j), hc (a i jm)]
    change (c₀ + c₁ * a i j - (c₀ + c₁ * a i jm)) / (a i j - a i jm) = c₁
    field_simp [hden1]; ring
  have hθ2 : theta a φ π i j1 = c₁ := by
    unfold theta
    dsimp only
    rw [hsInf2]
    have hsub2 : k₂.val + 1 - 1 = k₁.val + 1 := by omega
    have hj1m : (⟨j1.val - 1, by omega⟩ : Fin (n + 1)) = j := by ext; simp [j1]
    rw [hsub2, hj1m, hx2, hx1, hc (a i j1), hc (a i j)]
    field_simp [hden2]; ring
  unfold alphaPi
  rw [if_neg (by omega : j.val ≠ 0), dif_pos hjn]
  change theta a φ π i j - theta a φ π i j1 = 0
  rw [hθ1, hθ2, sub_self]

/-! ## Section 6: Affine staircase representation on `FJ a J` and facetness -/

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
    · rw [if_pos ⟨hi, hjl⟩, hi]; simp only [stairVtx, vtx]
      have hjml : gridPt π k.val (π k) ≤ l :=
        Fin.le_iff_val_le_val.mpr (by have : (gridPt π (k.val + 1) (π k)).val ≤ l.val := hjl; omega)
      rw [min_eq_right hjl, min_eq_right hjml]
    · rw [if_neg (fun h => hjl h.2), hi]; simp only [stairVtx, vtx]
      have hljm : l ≤ gridPt π k.val (π k) := Fin.le_iff_val_le_val.mpr (by
        have : l.val < (gridPt π (k.val + 1) (π k)).val := not_le.mp hjl; omega)
      have hlj : l ≤ gridPt π (k.val + 1) (π k) :=
        Fin.le_iff_val_le_val.mpr (by have : l.val ≤ (gridPt π k.val (π k)).val := hljm; omega)
      rw [min_eq_left hlj, min_eq_left hljm, sub_self]
  · rw [if_neg (fun h => hi h.1)]; simp only [stairVtx, gridPt_succ_ne hπ k hi, sub_self]

private lemma fj_staircase_weights {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i))
    {J : Fin d → Finset (Fin (n + 1))} (hJ : IsJTuple J)
    {s : Fin d → Fin (n + 1) → ℝ} (hs : s ∈ FJ a J)
    {order : List (Fin d × Fin (n + 1))} (hlen : order.length = d * n)
    (hmem : ∀ p : Fin d × Fin (n + 1), p ∈ order ↔ 1 ≤ p.2.val)
    (hpw : order.Pairwise (leKey (Zmap a s)))
    {π : Fin (d * n) → Fin d} (hπ_def : ∀ k : Fin (d * n), π k = (order.get (k.cast hlen.symm)).1)
    (hπ : IsMovement π)
    (hgrid : ∀ k : Fin (d * n), gridPt π (k.val + 1) (π k) = (order.get (k.cast hlen.symm)).2)
    {s' : Fin d → Fin (n + 1) → ℝ} (hs' : s' ∈ FJ a J) :
    let zΘ' : ℕ → ℝ := fun k =>
      if h : 1 ≤ k ∧ k ≤ d * n then
        Zmap a s' (π ⟨k - 1, by omega⟩) (gridPt π k (π ⟨k - 1, by omega⟩))
      else 0
    let μ : Fin (d * n + 1) → ℝ := fun k =>
      if k.val = 0 then 1 - zΘ' 1
      else if k.val < d * n then zΘ' k.val - zΘ' (k.val + 1)
      else zΘ' (d * n)
    ∑ k, μ k = 1 ∧
    (∑ k : Fin (d * n + 1), μ k • stairVtx (vtx a) π k.val = s') ∧
    (∀ k : Fin (d * n + 1), ¬ (∀ i, gridPt π k.val i ∈ J i) → μ k = 0) := by
  intro zΘ' μ
  have hdn : 1 ≤ d * n := by nlinarith
  have hsum_μ : ∑ k : Fin (d * n + 1), μ k = 1 := by
    rw [Fin.sum_univ_succ]
    have h0 : μ 0 = 1 - zΘ' 1 := by simp [μ]
    rw [h0]
    have hrest : ∀ m : ℕ, m ≤ d * n →
        ∑ k : Fin m, (if k.val + 1 < d * n then zΘ' (k.val + 1) - zΘ' (k.val + 2)
          else zΘ' (d * n)) =
        if m = 0 then 0 else if m < d * n then zΘ' 1 - zΘ' (m + 1) else zΘ' 1 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), if_neg (Nat.succ_ne_zero m)]
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte, zero_add]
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
        ∑ k : Fin (d * n), (if k.val + 1 < d * n then zΘ' (k.val + 1) - zΘ' (k.val + 2)
          else zΘ' (d * n)) := by
      apply Finset.sum_congr rfl; intro k _; simp [μ]
    rw [htail, hrest (d * n) le_rfl, if_neg (by omega), if_neg (lt_irrefl _)]; ring
  have hcomb : ∑ k : Fin (d * n + 1), μ k • stairVtx (vtx a) π k.val = s' := by
    funext i l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have habel : ∀ m : ℕ, m ≤ d * n →
        (1 - zΘ' 1) * stairVtx (vtx a) π 0 i l +
          ∑ k : Fin m, (zΘ' (k.val + 1) - zΘ' (k.val + 2)) * stairVtx (vtx a) π (k.val + 1) i l =
        stairVtx (vtx a) π 0 i l +
          (∑ k : Fin m, zΘ' (k.val + 1) *
            (stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l)) -
          zΘ' (m + 1) * stairVtx (vtx a) π m i l := by
      intro m hm
      induction m with
      | zero => simp; ring
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hprev := ih (by omega); linarith
    have hlhs : ∑ k : Fin (d * n + 1), μ k * stairVtx (vtx a) π k.val i l =
        stairVtx (vtx a) π 0 i l +
          ∑ k : Fin (d * n), zΘ' (k.val + 1) *
            (stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l) := by
      rw [Fin.sum_univ_succ]
      have h0 : μ 0 = 1 - zΘ' 1 := by simp [μ]
      rw [h0]; simp only [Fin.val_zero]
      have htail : ∑ k : Fin (d * n), μ k.succ * stairVtx (vtx a) π k.succ.val i l =
          ∑ k : Fin (d * n), (zΘ' (k.val + 1) - zΘ' (k.val + 2)) * stairVtx (vtx a) π (k.val + 1) i l := by
        apply Finset.sum_congr rfl; intro k _
        simp only [Fin.val_succ, μ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hlt : k.val + 1 < d * n
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          have heq : k.val + 1 = d * n := by omega
          have hz0 : zΘ' (k.val + 2) = 0 := by dsimp [zΘ']; rw [dif_neg]; omega
          rw [heq, hz0, sub_zero]
      rw [htail, habel (d * n) le_rfl]
      have hz_end : zΘ' (d * n + 1) = 0 := by dsimp [zΘ']; rw [dif_neg]; omega
      rw [hz_end, zero_mul, sub_zero]
    rw [hlhs]
    have hv0 : stairVtx (vtx a) π 0 i l = a i 0 := by simp [stairVtx, gridPt_zero, vtx]
    rw [hv0]
    have hterm : ∀ k : Fin (d * n),
        zΘ' (k.val + 1) * (stairVtx (vtx a) π (k.val + 1) i l - stairVtx (vtx a) π k.val i l) =
        if π k = i ∧ gridPt π (k.val + 1) i ≤ l then
          s' i (gridPt π (k.val + 1) i) - s' i (gridPt π k.val i)
        else 0 := by
      intro k
      rw [stairVtx_diff_eq a hπ k i l]
      by_cases hcond : π k = i ∧ gridPt π (k.val + 1) i ≤ l
      · rcases hcond with ⟨hpi, hle⟩
        rw [if_pos ⟨hpi.symm, hpi ▸ hle⟩, if_pos ⟨hpi, hle⟩]
        have hzΘ_k : zΘ' (k.val + 1) = Zmap a s' i (gridPt π (k.val + 1) i) := by
          dsimp only [zΘ']; rw [dif_pos ⟨by omega, by omega⟩]
          have hk_eq : (⟨k.val + 1 - 1, by omega⟩ : Fin (d * n)) = k := Fin.ext (by simp)
          rw [hk_eq, hpi]
        rw [hzΘ_k, hpi]
        set j := gridPt π (k.val + 1) i
        set jm := gridPt π k.val i
        have hj_succ : j.val = jm.val + 1 := by have := gridPt_succ_eq hπ k; rwa [hpi] at this
        unfold Zmap; rw [dif_neg (by omega : j.val ≠ 0)]
        have hjm_eq : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = jm := Fin.ext (by simp; omega)
        rw [hjm_eq]
        exact div_mul_cancel₀ _ (sub_pos.mpr (ha i (Fin.lt_def.mpr (by omega)))).ne'
      · have h1 : ¬ (i = π k ∧ gridPt π (k.val + 1) (π k) ≤ l) := by
          rintro ⟨hpi, hle⟩; exact hcond ⟨hpi.symm, hpi.symm ▸ hle⟩
        rw [if_neg h1, if_neg hcond, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin (d * n) => π k = i ∧ gridPt π (k.val + 1) i ≤ l),
          (s' i (gridPt π (k.val + 1) i) - s' i (gridPt π k.val i)) =
        ∑ m : Fin l.val, (s' i ⟨m.val + 1, by omega⟩ - s' i ⟨m.val, by omega⟩) := by
      apply Finset.sum_bij (fun k hk =>
        ⟨(gridPt π k.val i).val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hsucc := gridPt_succ_eq hπ k; rw [hk.1] at hsucc
          have : (gridPt π (k.val + 1) i).val ≤ l.val := hk.2; omega⟩)
      · intro k _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have heq' : (gridPt π k₁.val i).val = (gridPt π k₂.val i).val := by
          simpa using congrArg Fin.val heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h1 : (gridPt π (k₁.val + 1) i).val ≤ (gridPt π k₂.val i).val :=
            gridPt_mono π i (Nat.succ_le_of_lt hlt)
          have hs1 := gridPt_succ_eq hπ k₁; rw [hk₁.1] at hs1; omega
        · have h2 : (gridPt π (k₂.val + 1) i).val ≤ (gridPt π k₁.val i).val :=
            gridPt_mono π i (Nat.succ_le_of_lt hlt)
          have hs2 := gridPt_succ_eq hπ k₂; rw [hk₂.1] at hs2; omega
      · intro m _
        have hm_lt : m.val < l.val := m.isLt
        set target := m.val + 1
        have hdn_mem : d * n ∈ {t : ℕ | target ≤ (gridPt π t i).val} := by
          show target ≤ (gridPt π (d * n) i).val
          rw [gridPt_last hπ i]; change m.val + 1 ≤ n; omega
        set t₀ := sInf {t : ℕ | target ≤ (gridPt π t i).val}
        have ht₀_mem : target ≤ (gridPt π t₀ i).val := Nat.sInf_mem ⟨d * n, hdn_mem⟩
        have ht₀_pos : 1 ≤ t₀ := by
          by_contra h0; have : t₀ = 0 := by omega
          rw [this, gridPt_zero] at ht₀_mem; simp [target] at ht₀_mem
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
          have := gridPt_succ_ne hπ k (Ne.symm hne); rw [hk1] at this
          have : (gridPt π t₀ i).val = (gridPt π k.val i).val := congrArg Fin.val this; omega
        have hsucc := gridPt_succ_eq hπ k; rw [hpi, hk1] at hsucc
        have hkm : (gridPt π k.val i).val = m.val := by omega
        have hk_succ_val : (gridPt π (k.val + 1) i).val = m.val + 1 := by rw [hk1]; omega
        refine ⟨k, ?_, Fin.ext hkm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpi, Fin.le_iff_val_le_val.mpr (by omega)⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hsucc := gridPt_succ_eq hπ k; rw [hk.1] at hsucc
        congr 2; ext; simp [hsucc]
    rw [hsum_eq]
    have htelesc : ∀ r : ℕ, (hr : r ≤ n) →
        ∑ m : Fin r, (s' i ⟨m.val + 1, by omega⟩ - s' i ⟨m.val, by omega⟩) =
          s' i ⟨r, by omega⟩ - s' i 0 := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]; ring
    rw [htelesc l.val (Nat.le_of_lt_succ l.isLt)]
    have hl_eq : (⟨l.val, by omega⟩ : Fin (n + 1)) = l := Fin.ext rfl
    rw [hl_eq, fj_col_zero hs' i]; ring
  refine ⟨hsum_μ, hcomb, ?_⟩
  intro k hbad
  push Not at hbad
  obtain ⟨i, hi_not⟩ := hbad
  have hk_ne0 : k.val ≠ 0 := by
    intro h0; rw [h0, gridPt_zero] at hi_not; exact hi_not (hJ i).1
  have hk_lt : k.val < d * n := by
    by_contra hge
    have heq : k.val = d * n := by omega
    rw [heq, gridPt_last hπ] at hi_not; exact hi_not (hJ i).2
  set j := gridPt π k.val i
  obtain ⟨hj1, hjn, hz'_eq⟩ := zmap_eq_succ_of_not_mem_J ha hJ hs' i hi_not
  obtain ⟨k₁, k₂, hk_succ, hk₁, hk₂⟩ := adjacent_moves_outside_J ha hJ hs hlen hmem hpw i hi_not
  set j1 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  have hpi1 : π k₁ = i := by rw [hπ_def k₁, hk₁]
  have hpi2 : π k₂ = i := by rw [hπ_def k₂, hk₂]
  have hg1 : gridPt π (k₁.val + 1) i = j := by
    have := hgrid k₁; rw [hpi1, hk₁] at this; exact this
  have hg2 : gridPt π (k₂.val + 1) i = j1 := by
    have := hgrid k₂; rw [hpi2, hk₂] at this; exact this
  -- Show k.val = k₁.val + 1 = k₂.val
  have hk_ge : k₁.val + 1 ≤ k.val := by
    by_contra hlt
    have hle : k.val ≤ k₁.val := by omega
    have hm : (gridPt π k.val i).val ≤ (gridPt π k₁.val i).val := gridPt_mono π i hle
    have hs1 := gridPt_succ_eq hπ k₁; rw [hpi1, hg1] at hs1
    omega
  have hk_le : k.val ≤ k₂.val := by
    by_contra hgt
    have hge : k₂.val + 1 ≤ k.val := by omega
    have hm : (gridPt π (k₂.val + 1) i).val ≤ (gridPt π k.val i).val := gridPt_mono π i hge
    rw [hg2] at hm
    have : j.val + 1 ≤ j.val := hm
    omega
  have hk_eq1 : k.val = k₁.val + 1 := by omega
  have hk_eq2 : k.val = k₂.val := by omega
  dsimp only [μ]
  rw [if_neg hk_ne0, if_pos hk_lt]
  dsimp only [zΘ']
  rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
  have hf1 : (⟨k.val - 1, by omega⟩ : Fin (d * n)) = k₁ := Fin.ext (by simp; omega)
  have hf2 : (⟨k.val + 1 - 1, by omega⟩ : Fin (d * n)) = k₂ := Fin.ext (by simp; omega)
  rw [hf1, hf2, hpi1, hpi2, hk_eq1, hg1, show k₁.val + 1 + 1 = k₂.val + 1 by omega, hg2]
  linarith

private lemma stairVtx_mem_FJ {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    (J : Fin d → Finset (Fin (n + 1))) (π : Fin (d * n) → Fin d) {k : ℕ}
    (hk : ∀ i, gridPt π k i ∈ J i) :
    stairVtx (vtx a) π k ∈ FJ a J := by
  intro i
  exact subset_convexHull ℝ (vtx a i '' (J i : Set (Fin (n + 1)))) ⟨gridPt π k i, hk i, rfl⟩

private lemma compact_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ) :
    IsCompact (Q a) := by
  have hQ : Q a = Set.pi Set.univ (fun i => convexHull ℝ (Set.range (vtx a i))) := by
    ext s; simp [Q, prodSimplex]
  rw [hQ]
  exact isCompact_univ_pi fun i => (Set.finite_range (vtx a i)).isCompact_convexHull (𝕜 := ℝ)

private lemma concOn_bddAbove_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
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

private lemma concOn_FJ_le_Q {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (J : Fin d → Finset (Fin (n + 1))) {s' : Fin d → Fin (n + 1) → ℝ} (hs' : s' ∈ FJ a J) :
    concOn (FJ a J) (phiBar φ) s' ≤ concOn (Q a) (phiBar φ) s' := by
  unfold concOn
  apply csSup_le_csSup (concOn_bddAbove_Q a hφ s')
  · exact ⟨phiBar φ s', 1, fun _ => 1, fun _ => s', fun _ => zero_le_one, by simp,
      fun _ => hs', by simp, by simp⟩
  · rintro y ⟨m, w, p, hw0, hw1, hp, hcomb, rfl⟩
    exact ⟨m, w, p, hw0, hw1, fun k => FJ_subset_Q a J (hp k), hcomb, rfl⟩

private lemma concOn_FJ_bddAbove {d n : ℕ} (a : Fin d → Fin (n + 1) → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (J : Fin d → Finset (Fin (n + 1))) (x : Fin d → Fin (n + 1) → ℝ) :
    BddAbove {y : ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (p : Fin m → Fin d → Fin (n + 1) → ℝ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ FJ a J) ∧
      ∑ k, w k • p k = x ∧ y = ∑ k, w k * phiBar φ (p k)} := by
  obtain ⟨M, hM⟩ := concOn_bddAbove_Q a hφ x
  refine ⟨M, ?_⟩
  rintro y ⟨m, w, p, hw0, hw1, hp, hcomb, rfl⟩
  exact hM ⟨m, w, p, hw0, hw1, fun k => FJ_subset_Q a J (hp k), hcomb, rfl⟩

private lemma affine_ip_comb {d n m : ℕ} (α : Fin d → Fin (n + 1) → ℝ) (b : ℝ)
    (w : Fin m → ℝ) (hw1 : ∑ k, w k = 1) (p : Fin m → Fin d → Fin (n + 1) → ℝ) :
    ip α (∑ k, w k • p k) + b = ∑ k, w k * (ip α (p k) + b) := by
  unfold ip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw1, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

end Cor2Helpers

open Cor2Helpers in
theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (a : Fin d → Fin (n + 1) → ℝ) (ha : ∀ i, StrictMono (a i)) (φ : (Fin d → ℝ) → ℝ) (hφ : Continuous φ)
    (J : Fin d → Finset (Fin (n + 1))) (hJ : IsJTuple J) (s : Fin d → Fin (n + 1) → ℝ) (hs : s ∈ FJ a J)
    (hsup : Supermodularity.Monotonicity.SupermodularOn (phiBar φ) (vertQ a))
    (hext : ConcaveExtendable (Q a) (vertQ a) (phiBar φ)) :
    IsTightFacet (FJ a J) (concOn (FJ a J) (phiBar φ))
        (fun s' => ip ((alg1Prog a φ s).run 0).1.1 s' + ((alg1Prog a φ s).run 0).1.2) s ∧
      (IsMultilinear φ → ∀ i j, j ∉ J i → ((alg1Prog a φ s).run 0).1.1 i j = 0) := by
  obtain ⟨order, hlen, _hnodup, hmem, hpw, hπ, hgrid, hsort, hout⟩ :=
    alg1Prog_order_spec hd a ha φ s hs
  set π : Fin (d * n) → Fin d := fun k => (order.get (k.cast hlen.symm)).1
  have hQ_facet : IsTightFacet (Q a) (concOn (Q a) (phiBar φ))
      (fun s' => ip ((alg1Prog a φ s).run 0).1.1 s' + ((alg1Prog a φ s).run 0).1.2) s := by
    obtain ⟨_, hC⟩ := corollary_1
    exact (hC d n hd hn a ha φ hφ hext hsup s (FJ_subset_Q a J hs)).2
  rw [hout] at hQ_facet ⊢
  dsimp only at hQ_facet ⊢
  set h : (Fin d → Fin (n + 1) → ℝ) → ℝ := fun s' => ip (alphaPi a φ π) s' + bPi a φ π
  have h15 := (eq_15_interpolation hd hn a ha φ hφ π hπ).2.1
  have hvalid : ∀ s' ∈ FJ a J, concOn (FJ a J) (phiBar φ) s' ≤ h s' := by
    intro s' hs'
    exact (concOn_FJ_le_Q a hφ J hs').trans (hQ_facet.1 s' (FJ_subset_Q a J hs'))
  refine ⟨⟨hvalid, ?_, ?_⟩, ?_⟩
  · -- Tightness at s in concOn (FJ a J)
    refine ⟨hs, le_antisymm (hvalid s hs) ?_⟩
    have hwt := fj_staircase_weights hd hn a ha hJ hs hlen hmem hpw (fun _ => rfl) hπ hgrid hs
    set zΘ : ℕ → ℝ := fun k =>
      if h : 1 ≤ k ∧ k ≤ d * n then
        Zmap a s (π ⟨k - 1, by omega⟩) (gridPt π k (π ⟨k - 1, by omega⟩))
      else 0
    set μ : Fin (d * n + 1) → ℝ := fun k =>
      if k.val = 0 then 1 - zΘ 1
      else if k.val < d * n then zΘ k.val - zΘ (k.val + 1)
      else zΘ (d * n)
    have hdn : 1 ≤ d * n := by nlinarith
    have hμ_nonneg : ∀ k : Fin (d * n + 1), 0 ≤ μ k := by
      intro k
      dsimp only [μ]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0]
        dsimp only [zΘ]; rw [dif_pos ⟨le_refl 1, hdn⟩]
        have hpos : 1 ≤ (gridPt π 1 (π ⟨0, by omega⟩)).val := by
          have := gridPt_succ_eq hπ ⟨0, by omega⟩
          rw [gridPt_zero] at this; simp at this; omega
        linarith [(zmap_bounds_on_FJ ha hs (π ⟨0, by omega⟩) hpos).2]
      · rw [if_neg hk0]
        by_cases hkn : k.val < d * n
        · rw [if_pos hkn]
          dsimp only [zΘ]; rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
          have hle := hsort ⟨k.val - 1, by omega⟩ ⟨k.val, hkn⟩ (Fin.mk_le_mk.mpr (by omega))
          have h1 : k.val - 1 + 1 = k.val := by omega
          have h2 : k.val + 1 - 1 = k.val := by omega
          simp only [h1] at hle; simp only [h2]
          linarith
        · rw [if_neg hkn]
          dsimp only [zΘ]; rw [dif_pos ⟨hdn, le_refl _⟩]
          have hpos : 1 ≤ (gridPt π (d * n) (π ⟨d * n - 1, by omega⟩)).val := by
            rw [gridPt_last hπ]; exact hn
          exact (zmap_bounds_on_FJ ha hs (π ⟨d * n - 1, by omega⟩) hpos).1
    -- Restrict to good vertices G = {k | ∀ i, gridPt π k.val i ∈ J i}
    classical
    let G : Finset (Fin (d * n + 1)) :=
      Finset.univ.filter (fun k : Fin (d * n + 1) => ∀ i, gridPt π k.val i ∈ J i)
    let e : Fin G.card ≃ G := G.equivFin.symm
    let wG : Fin G.card → ℝ := fun r => μ (e r).1
    let pG : Fin G.card → Fin d → Fin (n + 1) → ℝ := fun r => stairVtx (vtx a) π (e r).1.val
    have hwG0 : ∀ r, 0 ≤ wG r := fun r => hμ_nonneg (e r).1
    have hsum_G : ∑ k ∈ G, μ k = 1 := by
      rw [← hwt.1]
      apply Finset.sum_subset (Finset.subset_univ G)
      intro k _ hkG
      have hbad : ¬ (∀ i, gridPt π k.val i ∈ J i) := by
        intro hgood; exact hkG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgood⟩)
      exact hwt.2.2 k hbad
    have hwG1 : ∑ r : Fin G.card, wG r = 1 := by
      rw [← hsum_G, ← Finset.sum_attach G]
      exact Equiv.sum_comp e (fun x : G => μ x.1)
    have hpG_mem : ∀ r, pG r ∈ FJ a J := fun r =>
      stairVtx_mem_FJ a J π (Finset.mem_filter.mp (e r).2).2
    have hcomb_G : ∑ r : Fin G.card, wG r • pG r = s := by
      have hsub : ∑ k ∈ G, μ k • stairVtx (vtx a) π k.val = s := by
        rw [← hwt.2.1]
        apply Finset.sum_subset (Finset.subset_univ G)
        intro k _ hkG
        have hbad : ¬ (∀ i, gridPt π k.val i ∈ J i) := by
          intro hgood; exact hkG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgood⟩)
        have hμk : μ k = 0 := hwt.2.2 k hbad
        rw [hμk, zero_smul]
      rw [← hsub, ← Finset.sum_attach G]
      exact Equiv.sum_comp e (fun x : G => μ x.1 • stairVtx (vtx a) π x.1.val)
    have hhs_eq : h s = ∑ r : Fin G.card, wG r * phiBar φ (pG r) := by
      dsimp only [h]
      rw [← hcomb_G, affine_ip_comb _ _ wG hwG1 pG]
      apply Finset.sum_congr rfl; intro r _
      rw [h15 (e r).1]
    rw [hhs_eq]
    exact le_csSup (concOn_FJ_bddAbove a hφ J s) ⟨G.card, wG, pG, hwG0, hwG1, hpG_mem, hcomb_G, rfl⟩
  · -- Facet dimension: vectorSpan ℝ T = vectorSpan ℝ (FJ a J)
    set T := {s' ∈ FJ a J | concOn (FJ a J) (phiBar φ) s' = h s'}
    have hvs_eq : vectorSpan ℝ T = vectorSpan ℝ (FJ a J) := by
      apply le_antisymm
      · exact vectorSpan_mono ℝ (fun _ hx => hx.1)
      · classical
        let G : Finset (Fin (d * n + 1)) :=
          Finset.univ.filter (fun k : Fin (d * n + 1) => ∀ i, gridPt π k.val i ∈ J i)
        have hG_sub_T : ∀ k ∈ G, stairVtx (vtx a) π k.val ∈ T := by
          intro k hk
          have hmem_FJ : stairVtx (vtx a) π k.val ∈ FJ a J :=
            stairVtx_mem_FJ a J π (Finset.mem_filter.mp hk).2
          refine ⟨hmem_FJ, le_antisymm (hvalid _ hmem_FJ) ?_⟩
          have hval : h (stairVtx (vtx a) π k.val) = phiBar φ (stairVtx (vtx a) π k.val) := h15 k
          rw [hval]
          exact le_csSup (concOn_FJ_bddAbove a hφ J _)
            ⟨1, fun _ => 1, fun _ => stairVtx (vtx a) π k.val,
              fun _ => zero_le_one, by simp, fun _ => hmem_FJ, by simp, by simp⟩
        have hFJ_sub : FJ a J ⊆ (affineSpan ℝ T : Set _) := by
          intro s' hs'
          have hwt := fj_staircase_weights hd hn a ha hJ hs hlen hmem hpw (fun _ => rfl) hπ hgrid hs'
          set zΘ' : ℕ → ℝ := fun k =>
            if h : 1 ≤ k ∧ k ≤ d * n then
              Zmap a s' (π ⟨k - 1, by omega⟩) (gridPt π k (π ⟨k - 1, by omega⟩))
            else 0
          set μ : Fin (d * n + 1) → ℝ := fun k =>
            if k.val = 0 then 1 - zΘ' 1
            else if k.val < d * n then zΘ' k.val - zΘ' (k.val + 1)
            else zΘ' (d * n)
          have hsum_G : ∑ k ∈ G, μ k = 1 := by
            rw [← hwt.1]
            apply Finset.sum_subset (Finset.subset_univ G)
            intro k _ hkG
            exact hwt.2.2 k (fun hgood => hkG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgood⟩))
          have hcomb_G : ∑ k ∈ G, μ k • stairVtx (vtx a) π k.val = s' := by
            rw [← hwt.2.1]
            apply Finset.sum_subset (Finset.subset_univ G)
            intro k _ hkG
            have hμk : μ k = 0 :=
              hwt.2.2 k (fun hgood => hkG (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgood⟩))
            rw [hμk, zero_smul]
          rw [← hcomb_G]
          have hsum_G' : ∑ k : G, μ k.1 = 1 := by
            rw [← hsum_G, ← Finset.sum_attach G]; rfl
          have hcomb_G' : ∑ k ∈ G, μ k • stairVtx (vtx a) π k.val =
              Finset.univ.affineCombination ℝ (fun k : G => stairVtx (vtx a) π k.1.val) (fun k : G => μ k.1) := by
            rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_G', ← Finset.sum_attach G]
            rfl
          rw [hcomb_G']
          have hmem_span : Finset.univ.affineCombination ℝ
              (fun k : G => stairVtx (vtx a) π k.1.val) (fun k : G => μ k.1) ∈
              affineSpan ℝ (Set.range (fun k : G => stairVtx (vtx a) π k.1.val)) :=
            affineCombination_mem_affineSpan hsum_G' (fun k : G => stairVtx (vtx a) π k.1.val)
          have hsub_img : Set.range (fun k : G => stairVtx (vtx a) π k.1.val) ⊆ T := by
            rintro _ ⟨k, rfl⟩; exact hG_sub_T k.1 k.2
          exact affineSpan_mono ℝ hsub_img hmem_span
        rw [vectorSpan_def, Submodule.span_le]
        rintro v ⟨x, hx, y, hy, rfl⟩
        rw [← direction_affineSpan ℝ T]
        exact AffineSubspace.vsub_mem_direction (hFJ_sub hx) (hFJ_sub hy)
    rw [hvs_eq]
  · -- Multilinear zero property
    intro hml i j hj
    exact multilinear_alphaPi_zero ha hml hJ hs hlen hmem hpw (fun _ => rfl) hπ hgrid i hj
