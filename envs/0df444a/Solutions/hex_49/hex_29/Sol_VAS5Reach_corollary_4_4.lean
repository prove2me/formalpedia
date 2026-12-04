-- Prove2me | solution 1 for VAS5Reach.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:44:08.212725+00:00
-- url     : https://prove2.me/submissions/0e7858ba-905e-4843-8cf2-3aabb805da27

import Mathlib
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz

namespace VAS5ReachC44Aux

theorem take_filterMap {α β : Type} (g : α → Option β) :
    ∀ (C : List α) (k : ℕ), k ≤ (C.filterMap g).length →
      ∃ K ≤ C.length, (C.take K).filterMap g = (C.filterMap g).take k
  | [], k, _ => ⟨0, by simp⟩
  | a :: C, k, hk => by
    cases h : g a with
    | none =>
      rw [List.filterMap_cons_none h] at hk ⊢
      obtain ⟨K, hK, e⟩ := take_filterMap g C k hk
      exact ⟨K + 1, by simpa using hK, by simp [List.filterMap_cons_none h, e]⟩
    | some b =>
      rw [List.filterMap_cons_some h] at hk ⊢
      cases k with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ k =>
        obtain ⟨K, hK, e⟩ := take_filterMap g C k (by simpa using hk)
        exact ⟨K + 1, by simpa using hK, by simp [List.filterMap_cons_some h, e]⟩

theorem sum_ite_lt {M : Type} [AddCommMonoid M] :
    ∀ (N K : ℕ) (f : Fin N → M),
      ∑ i : Fin N, (if (i : ℕ) < K then f i else 0) = ((List.ofFn f).take K).sum
  | 0, K, f => by simp
  | N + 1, K, f => by
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    cases K with
    | zero => simp
    | succ K =>
      simp only [Fin.val_zero, Nat.zero_lt_succ, if_true, Fin.val_succ, Nat.add_lt_add_iff_right,
        List.take_succ_cons, List.sum_cons]
      rw [sum_ite_lt N K (fun i => f i.succ)]

theorem sum_filter_lt {M : Type} [AddCommMonoid M] (N K : ℕ) (f : Fin N → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < K), f i = ((List.ofFn f).take K).sum := by
  rw [Finset.sum_filter, sum_ite_lt]

theorem sum_split {n d : ℕ} (w : Fin n → Fin d → ℝ) (u : Fin d → ℝ) :
    ∀ P : List (Fin (n + n)),
      (P.map (fun a : Fin (n + n) => if h : (a : ℕ) < n then w ⟨a, h⟩ else u)).sum =
        ((P.filterMap (fun a : Fin (n + n) => if h : (a : ℕ) < n then
            some (⟨a, h⟩ : Fin n) else none)).map w).sum
        + ((P.filterMap (fun a : Fin (n + n) => if h : n ≤ (a : ℕ) then
            some (⟨a - n, by have := a.isLt; omega⟩ : Fin n) else none)).length : ℝ) • u
  | [] => by simp
  | a :: P => by
    have ih := sum_split w u P
    by_cases h : (a : ℕ) < n
    · have h' : ¬ n ≤ (a : ℕ) := by omega
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, h, h', dif_pos, dif_neg,
        not_false_eq_true, ih]
      abel
    · have h' : n ≤ (a : ℕ) := by omega
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, h, h', dif_pos, dif_neg,
        not_false_eq_true, ih, List.length_cons]
      push_cast
      rw [add_smul, one_smul]
      abel

end VAS5ReachC44Aux

open VAS5ReachC44Aux in
theorem solution (d n : ℕ) (v : Fin n → Fin d → ℚ) (M : ℚ) (hM : 0 ≤ M)
    (hv : ∀ i j, |v i j| ≤ M) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, k ≤ n → ∀ j : Fin d,
      min 0 (∑ i, v i j) - (d : ℚ) * M ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), v (σ i) j := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun k _ j => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.filter_empty, min_self, zero_sub,
      neg_nonpos]
    positivity
  rcases hM.eq_or_lt with hM0 | hMpos
  · have h0 : ∀ i j, v i j = 0 := fun i j => abs_nonpos_iff.mp (hM0 ▸ hv i j)
    refine ⟨1, fun k _ j => ?_⟩
    simp [h0, ← hM0]
  let g : Fin (n + n) → Option (Fin n) := fun a => if h : (a : ℕ) < n then some ⟨a, h⟩ else none
  let g' : Fin (n + n) → Option (Fin n) := fun a => if h : n ≤ (a : ℕ) then
    some (⟨a - n, by have := a.isLt; omega⟩ : Fin n) else none
  let w : Fin n → Fin d → ℝ := fun i j => (v i j : ℝ)
  let z : Fin d → ℝ := ∑ i, w i
  let u : Fin d → ℝ := (-(1 / (n : ℝ))) • z
  let xR : Fin (n + n) → Fin d → ℝ := fun a => if h : (a : ℕ) < n then w ⟨a, h⟩ else u
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hw : ∀ i j, |w i j| ≤ (M : ℝ) := fun i j => by
    simp only [w]; exact_mod_cast hv i j
  have hz : ∀ j, z j = ∑ i, w i j := fun j => by simp [z, Finset.sum_apply]
  have hu : ∀ j, |u j| ≤ (M : ℝ) := fun j => by
    have h1 : |z j| ≤ n * M := by
      rw [hz]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun i _ => hw i j)).trans ?_
      simp
    simp only [u, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_div, abs_one, Nat.abs_cast]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnR]
    linarith
  have hxR : ∀ a j, |xR a j| ≤ (M : ℝ) := fun a j => by
    simp only [xR]; split_ifs
    · exact hw _ _
    · exact hu _
  have hsum : ∑ a, xR a = 0 := by
    rw [Fin.sum_univ_add]
    have e1 : ∀ i : Fin n, xR (Fin.castAdd n i) = w i := fun i => by simp [xR]
    have e2 : ∀ i : Fin n, xR (Fin.natAdd n i) = u := fun i => by simp [xR]
    simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [u, z]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    field_simp
    simp
  obtain ⟨τ, hτ⟩ := IPProximity.Eisenbrand.steinitz (E := Fin d → ℝ) (m := d) (n := n + n)
    (Module.finrank_fin_fun ℝ) (fun a => ((M : ℝ)⁻¹) • xR a)
    (by rw [← Finset.smul_sum, hsum, smul_zero])
    (fun a => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hMR]
      rw [inv_mul_le_iff₀ hMR, mul_one]
      exact hxR a j)
  have hS : ∀ K ≤ n + n, ∀ j, -((d : ℝ) * M) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + n) => (a : ℕ) < K), xR (τ a) j := by
    intro K hK j
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, neg_nonpos]
      positivity
    have h1 := (norm_le_pi_norm (∑ a ∈ Finset.univ.filter (fun a : Fin (n + n) => (a : ℕ) < K),
      ((M : ℝ)⁻¹) • xR (τ a)) j).trans (hτ K hK0 hK)
    rw [← Finset.smul_sum, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Finset.sum_apply] at h1
    have h2 := neg_abs_le ((M : ℝ)⁻¹ * ∑ c ∈ Finset.univ.filter
      (fun a : Fin (n + n) => (a : ℕ) < K), xR (τ c) j)
    have h3 : -(d : ℝ) ≤ (M : ℝ)⁻¹ * ∑ c ∈ Finset.univ.filter
      (fun a : Fin (n + n) => (a : ℕ) < K), xR (τ c) j := by linarith
    rw [le_inv_mul_iff₀ hMR] at h3
    linarith
  let C := List.ofFn τ
  let L := C.filterMap g
  have hCnd : C.Nodup := List.nodup_ofFn.mpr τ.injective
  have hLnd : L.Nodup := hCnd.filterMap (by
    intro a a' b hb hb'
    simp only [g, Option.mem_def] at hb hb'
    split_ifs at hb hb' with h1 h2
    simp only [Option.some.injEq] at hb hb'
    subst hb
    have := congrArg Fin.val hb'
    simp only at this
    exact Fin.ext this.symm)
  have hLmem : ∀ i, i ∈ L := fun i => by
    have hmemC : (⟨i, by omega⟩ : Fin (n + n)) ∈ C :=
      List.mem_ofFn.mpr ⟨τ.symm _, τ.apply_symm_apply _⟩
    have hgi : g ⟨i, by omega⟩ = some i := by simp [g]
    exact List.mem_filterMap.mpr ⟨_, hmemC, hgi⟩
  have hLlen : L.length = n := by
    rw [← List.toFinset_card_of_nodup hLnd]
    have : L.toFinset = Finset.univ := by ext i; simp [hLmem i]
    rw [this, Finset.card_univ, Fintype.card_fin]
  let σ : Equiv.Perm (Fin n) := (finCongr hLlen.symm).trans (hLnd.getEquivOfForallMemList L hLmem)
  have hσ : List.ofFn (fun i => w (σ i)) = L.map w := by
    refine List.ext_get (by simp [hLlen]) (fun m h1 h2 => ?_)
    simp [σ, List.Nodup.getEquivOfForallMemList]
    rfl
  refine ⟨σ, fun k hk j => ?_⟩
  obtain ⟨K, hK, hKe⟩ := take_filterMap g C k (by rw [hLlen]; exact hk)
  have hKN : K ≤ n + n := by simpa [C] using hK
  have hcomb : ((C.take K).map xR).sum =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + n) => (a : ℕ) < K), xR (τ a) := by
    rw [sum_filter_lt, show (List.ofFn fun a => xR (τ a)) = C.map xR from
      (by simp only [C, List.map_ofFn]; rfl), List.map_take]
  have hp : (((C.filterMap g).take k).map w).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), w (σ i) := by
    rw [sum_filter_lt, hσ, List.map_take]
  have hlen' : ((C.take K).filterMap g').length ≤ n := by
    have hnd := (hCnd.sublist (List.take_sublist K C)).filterMap (f := g') (by
      intro a a' b hb hb'
      simp only [g', Option.mem_def] at hb hb'
      split_ifs at hb hb' with h1 h2
      simp only [Option.some.injEq] at hb hb'
      subst hb
      have := congrArg Fin.val hb'
      simp only at this
      have := a.isLt; have := a'.isLt
      exact Fin.ext (by omega))
    simpa using hnd.length_le_card
  set c : ℕ := ((C.take K).filterMap g').length with hc
  have hcR : (c : ℝ) ≤ n := by exact_mod_cast hlen'
  have hcR0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsplit : ((C.take K).map xR).sum =
      (((C.take K).filterMap g).map w).sum + (c : ℝ) • u := sum_split w u (C.take K)
  rw [hcomb, hKe, hp] at hsplit
  have key := congrFun hsplit j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at key
  have hSj := hS K hKN j
  have huj : u j = -(1 / (n : ℝ)) * z j := by simp [u]
  have hreal : min 0 (z j) - (d : ℝ) * M ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), w (σ i) j := by
    rw [huj] at key
    have hq : (c : ℝ) * (-(1 / (n : ℝ)) * z j) = -((c / n) * z j) := by ring
    rw [hq] at key
    have hcn : (c : ℝ) / n ≤ 1 := (div_le_one hnR).mpr hcR
    have hcn0 : (0 : ℝ) ≤ c / n := div_nonneg hcR0 hnR.le
    rcases le_total 0 (z j) with hz0 | hz0
    · rw [min_eq_left hz0]
      nlinarith
    · rw [min_eq_right hz0]
      nlinarith
  rw [hz] at hreal
  have : ((min 0 (∑ i, v i j) - (d : ℚ) * M : ℚ) : ℝ) ≤
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), v (σ i) j : ℚ) : ℝ) := by
    push_cast
    exact hreal
  exact_mod_cast this
