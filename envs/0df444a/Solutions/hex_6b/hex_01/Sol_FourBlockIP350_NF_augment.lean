-- Prove2me | solution 1 for FourBlockIP350.NF.augment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:35:52.197492+00:00
-- url     : https://prove2.me/submissions/5e7c7c38-1e05-4eaf-a57e-5dad240edc94

import Mathlib
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz
import Theorems.hex_ea.hex_31.Thm_FourBlockIP350_NF_graver_l1
namespace FourBlockIP350.NF.Gen
open FourBlockIP350.Main Matrix
open scoped BigOperators
theorem conf1_iff (a b : ℤ) :
    (0 ≤ a * b ∧ |a| ≤ |b|) ↔ ((0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2; exact Or.inl ⟨ha, h2⟩
    · rcases eq_or_lt_of_le ha with h | h
      · right; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rcases eq_or_lt_of_le ha with h | h
      · left; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h2; exact Or.inr ⟨by linarith, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨mul_nonneg h1 (by linarith), by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : (0:ℤ) ≤ b)]; exact h2⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos h2 (by linarith), by
        rw [abs_of_nonpos h2, abs_of_nonpos (by linarith : b ≤ 0)]; linarith⟩
theorem conf_iff' {τ : Type} (y x : τ → ℤ) :
    Conformal y x ↔ ∀ j, (0 ≤ y j ∧ y j ≤ x j) ∨ (x j ≤ y j ∧ y j ≤ 0) := by
  unfold FourBlockIP350.Main.Conformal; simp only [conf1_iff]
theorem conf_trans {τ : Type} {g y x : τ → ℤ} (h1 : Conformal g y) (h2 : Conformal y x) :
    Conformal g x := by
  rw [conf_iff'] at *
  intro j; have := h1 j; have := h2 j; omega
theorem conf_sub {τ : Type} {y x : τ → ℤ} (h : Conformal y x) : Conformal (x - y) x := by
  rw [conf_iff'] at *
  intro j; have := h j; simp only [Pi.sub_apply]; omega
theorem conf_refl {τ : Type} (x : τ → ℤ) : Conformal x x := by
  rw [conf_iff']; intro j; omega
def IsMin {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (g : τ → ℤ) : Prop :=
  ∀ h : τ → ℤ, h ≠ 0 → A *ᵥ h = 0 → Conformal h g → h = g
theorem natAbs_sum_pos {τ : Type} [Fintype τ] (z : τ → ℤ) (hz : z ≠ 0) :
    0 < ∑ j, (z j).natAbs := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
theorem decomp_min {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conformal g x ∧ g ≠ 0 ∧ IsMin A g) ∧ gs.sum = x := by
  classical
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · exact ⟨[], by simp, by simp [hx0]⟩
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conformal y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := natAbs_sum_pos _ hxy0; omega) y hy rfl
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := natAbs_sum_pos _ hy0; omega) (x - y)
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero]) rfl
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3, a4⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3, a4⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3, a4⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hx, conf_refl _, hx0, fun h h0 hA hc => hsplit h hA hc h0⟩
theorem zero_subsum {ρ : Type} [Fintype ρ] (T L : ℕ) (vZ : Fin T → ρ → ℤ)
    (hb : ∀ t r, |vZ t r| ≤ (L : ℤ)) (hs : ∀ r, ∑ t, vZ t r = 0)
    (hlt : (2 * Fintype.card ρ * L + 1) ^ Fintype.card ρ < T) :
    ∃ W : Finset (Fin T), (∃ t ∈ W, True) ∧ (∃ t, t ∉ W) ∧ ∀ r, ∑ t ∈ W, vZ t r = 0 := by
  classical
  set m := Fintype.card ρ
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hs r]; simp
  have hvnorm : ∀ k, ‖v k‖ ≤ (L : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hb k r
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * L := by
    rcases Nat.eq_zero_or_pos L with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < L := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (L : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * L : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * L := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * L := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * L : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * L + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑L + 1 - -(↑m * ↑L) : ℤ) = ((2 * m * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * L + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  refine ⟨W.map σ.toEmbedding, ⟨σ b, ?_, trivial⟩, ⟨σ ⟨0, hT0⟩, ?_⟩, fun r => ?_⟩
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]; simp [W, hab]
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  · rw [Finset.sum_map]; exact hWsum r
theorem subsum_conf {τ : Type} {T : ℕ} (P : Fin T → τ → ℤ) (x : τ → ℤ)
    (hc : ∀ t, Conformal (P t) x) (hs : ∑ t, P t = x) (W : Finset (Fin T)) :
    Conformal (∑ t ∈ W, P t) x ∧
    (∀ t ∈ W, P t ≠ 0 → ∑ t ∈ W, P t ≠ 0) ∧
    (∀ t ∉ W, P t ≠ 0 → ∑ t ∈ W, P t ≠ x) := by
  classical
  have hsj : ∀ j, ∑ t, P t j = x j := fun j => by rw [← hs, Finset.sum_apply]
  have key : ∀ j, (0 ≤ x j ∧ ∀ t, 0 ≤ P t j) ∨ (x j ≤ 0 ∧ ∀ t, P t j ≤ 0) := by
    intro j
    rcases le_total 0 (x j) with h | h
    · left; refine ⟨h, fun t => ?_⟩; have := (conf_iff' _ _).mp (hc t) j; omega
    · right; refine ⟨h, fun t => ?_⟩; have := (conf_iff' _ _).mp (hc t) j; omega
  have hsub : ∀ j, ∑ t ∈ W, P t j = ∑ t, P t j - ∑ t ∈ Finset.univ \ W, P t j := by
    intro j; rw [← Finset.sum_sdiff (Finset.subset_univ W)]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [conf_iff']; intro j
    rw [Finset.sum_apply]
    rcases key j with ⟨h0, hp⟩ | ⟨h0, hp⟩
    · left
      refine ⟨Finset.sum_nonneg (fun t _ => hp t), ?_⟩
      rw [hsub j, hsj j]
      have : 0 ≤ ∑ t ∈ Finset.univ \ W, P t j := Finset.sum_nonneg (fun t _ => hp t)
      linarith
    · right
      refine ⟨?_, Finset.sum_nonpos (fun t _ => hp t)⟩
      rw [hsub j, hsj j]
      have : ∑ t ∈ Finset.univ \ W, P t j ≤ 0 := Finset.sum_nonpos (fun t _ => hp t)
      linarith
  · intro t ht hne h0
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0j : ∑ t ∈ W, P t j = 0 := by rw [← Finset.sum_apply, h0]; rfl
    rcases key j with ⟨-, hp⟩ | ⟨-, hp⟩
    · have := Finset.single_le_sum (f := fun t => P t j) (fun t _ => hp t) ht
      have := hp t; omega
    · have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => -P t j)
        (Finset.singleton_subset_iff.mpr ht) (fun t _ _ => by have := hp t; omega)
      simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
      have := hp t; omega
  · intro t ht hne h0
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0j : ∑ t ∈ W, P t j = x j := by rw [← Finset.sum_apply, h0]
    have htc : t ∈ Finset.univ \ W := by simp [ht]
    rw [hsub j, hsj j] at h0j
    rcases key j with ⟨-, hp⟩ | ⟨-, hp⟩
    · have := Finset.single_le_sum (f := fun t => P t j) (fun t _ => hp t) htc
      have := hp t; omega
    · have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => -P t j)
        (Finset.singleton_subset_iff.mpr htc) (fun t _ _ => by have := hp t; omega)
      simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
      have := hp t; omega
section MB
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
theorem minimal_bound (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (x : τ → ℤ) (hx : A *ᵥ x = 0)
    (hmin : ∀ y, A *ᵥ y = 0 → Conformal y x → y ≠ 0 → y = x) :
    ∑ j, (x j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set T := ∑ j, (x j).natAbs with hT
  set S := Σ j : τ, Fin (x j).natAbs
  have hS : Fintype.card S = T := by simp [S, Fintype.card_sigma, hT]
  set e : Fin T ≃ S := (Fintype.equivFinOfCardEq hS).symm
  set sg : τ → ℤ := fun j => Int.sign (x j)
  set vZ : Fin T → ρ → ℤ := fun k r => A r (e k).1 * sg (e k).1
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvZsum : ∀ r, ∑ k, vZ k r = 0 := by
    intro r
    have h1 : ∑ k, vZ k r = ∑ s : S, A r s.1 * sg s.1 := by
      exact Equiv.sum_comp e (fun s : S => A r s.1 * sg s.1)
    rw [h1]
    have h2 : ∑ s : S, A r s.1 * sg s.1 = ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j :=
      Fintype.sum_sigma (fun s : S => A r s.1 * sg s.1)
    rw [h2]
    have h3 : ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j = (A *ᵥ x) r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have := Int.sign_mul_natAbs (x j)
      simp only [sg]; linear_combination (A r j) * this
    rw [h3, hx]; rfl
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hvZsum r]; simp
  have hvZb : ∀ k r, |vZ k r| ≤ (Δ : ℤ) := by
    intro k r
    simp only [vZ, sg, abs_mul]
    have : |Int.sign (x (e k).1)| ≤ 1 := by
      rcases Int.sign_trichotomy (x (e k).1) with h | h | h <;> rw [h] <;> simp
    have h0 := hA r (e k).1
    calc |A r (e k).1| * |Int.sign (x (e k).1)| ≤ Δ * 1 := by
          apply mul_le_mul h0 this (abs_nonneg _) (by positivity)
      _ = Δ := by ring
  have hvnorm : ∀ k, ‖v k‖ ≤ (Δ : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hvZb k r
  set m := Fintype.card ρ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * Δ := by
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (Δ : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * Δ : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * Δ := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * Δ := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * Δ : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * Δ + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑Δ + 1 - -(↑m * ↑Δ) : ℤ) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * Δ + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  set φ : Fin T → τ := fun i => (e (σ i)).1
  set cnt : τ → ℕ := fun j => (W.filter (fun i => φ i = j)).card
  have hfull : ∀ j, (Finset.univ.filter (fun i : Fin T => φ i = j)).card = (x j).natAbs := by
    intro j
    rw [← Fintype.card_subtype]
    have e1 : {i : Fin T // φ i = j} ≃ {s : S // s.1 = j} :=
      Equiv.subtypeEquiv ((σ.trans e)) (fun i => by simp [φ])
    rw [Fintype.card_congr (e1.trans (Equiv.sigmaSubtype j)), Fintype.card_fin]
  have hcnt_le : ∀ j, cnt j ≤ (x j).natAbs := by
    intro j; rw [← hfull j]
    apply Finset.card_le_card; intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  set y : τ → ℤ := fun j => sg j * (cnt j : ℤ)
  have hyker : A *ᵥ y = 0 := by
    funext r
    simp only [mulVec, dotProduct, y, Pi.zero_apply]
    rw [← hWsum r, ← Finset.sum_fiberwise W φ (fun i => vZ (σ i) r)]
    apply Finset.sum_congr rfl; intro j _
    have : ∀ i ∈ W.filter (fun i => φ i = j), vZ (σ i) r = A r j * sg j := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp only [vZ]; rw [← hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; simp only [cnt]; ring
  have hyconf : Conformal y x := by
    rw [conf_iff']; intro j
    have hc := hcnt_le j
    simp only [y, sg]
    rcases Int.sign_trichotomy (x j) with h | h | h <;> rw [h]
    · have : 0 < x j := Int.sign_eq_one_iff_pos.mp h
      left; constructor <;> omega
    · have : x j = 0 := Int.sign_eq_zero_iff_zero.mp h
      simp [this]
    · have : x j < 0 := Int.sign_eq_neg_one_iff_neg.mp h
      right; constructor <;> omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hbW : b ∈ W := by simp [W, hab]
    have hpos : 1 ≤ cnt (φ b) := by
      apply Finset.card_pos.mpr; exact ⟨b, by simp [hbW]⟩
    have hx0 : x (φ b) ≠ 0 := by have := hcnt_le (φ b); omega
    have := congrFun h0 (φ b)
    simp only [y, sg, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hx0 (Int.sign_eq_zero_iff_zero.mp h)
    · omega
  have hyx : y ≠ x := by
    intro hyx
    set z : Fin T := ⟨0, hT0⟩
    have hzW : z ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, z]; omega
    have hlt2 : cnt (φ z) < (x (φ z)).natAbs := by
      rw [← hfull (φ z)]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨z, by simp, by simp [hzW]⟩
      · intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := congrFun hyx (φ z)
    simp only [y, sg] at this
    have h2 := Int.sign_mul_natAbs (x (φ z))
    rcases Int.sign_trichotomy (x (φ z)) with h | h | h <;> rw [h] at this h2 <;> omega
  exact hyx (hmin y hyker hyconf hy0)
end MB
end FourBlockIP350.NF.Gen

namespace FourBlockIP350.NF.Gen
open FourBlockIP350.Main
open scoped BigOperators
theorem sign_mul_eq_abs {a b : ℤ} (hab : 0 ≤ a * b ∧ |a| ≤ |b|) :
    ((Int.sign b : ℤ) : ℝ) * (a : ℝ) = |(a : ℝ)| := by
  have := (conf1_iff a b).mp hab
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [Int.sign_eq_neg_one_of_neg hb]
    have : a ≤ 0 := by omega
    rw [abs_of_nonpos (by exact_mod_cast this)]; push_cast; ring
  · subst hb; have : a = 0 := by omega
    subst this; simp
  · rw [Int.sign_eq_one_of_pos hb]
    have : 0 ≤ a := by omega
    rw [abs_of_nonneg (by exact_mod_cast this)]; push_cast; ring
theorem cara {V : Type} [Fintype V] {m : ℕ} (h : V → ℤ) (P : Fin m → V → ℤ)
    (hc : ∀ t, Conformal (P t) h) (hne : ∀ t, P t ≠ 0) (hs : ∑ t, P t = h) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Fin m) (α : ι → ℝ),
      Fintype.card ι ≤ Fintype.card V ∧ (∀ i, 0 ≤ α i) ∧
      ∀ j, (h j : ℝ) = ∑ i, α i * (P (q i) j : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, by simp, fun e => e.elim, ?_⟩
    intro j; rw [← hs]; simp
  set sg : V → ℝ := fun j => ((Int.sign (h j) : ℤ) : ℝ)
  set φ : (V → ℝ) → ℝ := fun x => ∑ j, sg j * x j
  have φsum : ∀ {κ : Type} (s : Finset κ) (g : κ → ℝ) (y : κ → V → ℝ),
      φ (∑ i ∈ s, g i • y i) = ∑ i ∈ s, g i * φ (y i) := by
    intro κ s g y
    simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl
    intro j _; ring
  set PR : Fin m → V → ℝ := fun t j => (P t j : ℝ)
  set lp : Fin m → ℝ := fun t => ∑ j, |PR t j|
  have hφP : ∀ t, φ (PR t) = lp t := by
    intro t; simp only [φ, lp, PR, sg]
    exact Finset.sum_congr rfl (fun j _ => sign_mul_eq_abs (hc t j))
  have hlp : ∀ t, 0 < lp t := by
    intro t
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra hh; push Not at hh; exact hne t (funext hh)
    have : 0 < |PR t j| := by simp only [PR]; exact abs_pos.mpr (by exact_mod_cast hj)
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => |PR t j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  set z : Fin m → V → ℝ := fun t => (lp t)⁻¹ • PR t
  have hφz : ∀ t, φ (z t) = 1 := by
    intro t
    have := φsum ({()} : Finset Unit) (fun _ => (lp t)⁻¹) (fun _ => PR t)
    simp only [Finset.sum_singleton] at this
    simp only [z]; rw [this, hφP]; field_simp [(hlp t).ne']
  set Λ : ℝ := ∑ t, lp t
  have hΛ : 0 < Λ := Finset.sum_pos (fun t _ => hlp t) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hhR : (fun j => (h j : ℝ)) = ∑ t, PR t := by
    funext j; rw [Finset.sum_apply]; simp only [PR]; rw [← Int.cast_sum, ← Finset.sum_apply, hs]
  have hwz : ∑ t, lp t • z t = ∑ t, PR t := by
    apply Finset.sum_congr rfl; intro t _; simp only [z, smul_smul]
    rw [mul_inv_cancel₀ (hlp t).ne', one_smul]
  have hmem : (Finset.univ.centerMass lp z) ∈ convexHull ℝ (Set.range z) :=
    Finset.centerMass_mem_convexHull _ (fun t _ => (hlp t).le) hΛ (fun t _ => ⟨t, rfl⟩)
  obtain ⟨ι, hι, zz, ww, hrange, haff, hww, hwsum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hq : ∀ i, ∃ t, z t = zz i := fun i => hrange ⟨i, rfl⟩
  choose q hqz using hq
  have hφzz : ∀ i, φ (zz i) = 1 := fun i => by rw [← hqz i, hφz]
  have hlin : LinearIndependent ℝ zz := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum0 : ∑ i ∈ s, g i = 0 := by
      have := congrArg φ hg
      rw [φsum] at this
      simp only [hφzz, mul_one] at this
      simpa [φ] using this
    have hw : s.weightedVSub zz g = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s g zz hsum0 0,
        Finset.weightedVSubOfPoint_apply]
      simpa using hg
    exact haff s g hsum0 hw i hi
  have hcard : Fintype.card ι ≤ Fintype.card V := by
    have := hlin.fintype_card_le_finrank
    simpa using this
  refine ⟨ι, hι, q, fun i => Λ * ww i / lp (q i), hcard,
    fun i => div_nonneg (mul_nonneg hΛ.le (hww i).le) (hlp _).le, fun j => ?_⟩
  have hcm : Finset.univ.centerMass lp z = Λ⁻¹ • ∑ t, PR t := by
    rw [Finset.centerMass, hwz]
  have key : (fun j => (h j : ℝ)) = Λ • ∑ i, ww i • zz i := by
    rw [hcomb, hcm, smul_smul, mul_inv_cancel₀ hΛ.ne', one_smul, hhR]
  have := congrFun key j
  rw [this, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← hqz i]
  simp only [z, PR, Pi.smul_apply, smul_eq_mul]
  field_simp
end FourBlockIP350.NF.Gen

namespace FourBlockIP350.NF.Gen
open FourBlockIP350.Main Matrix
open scoped BigOperators
theorem decomp_fin {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ m, ∃ P : Fin m → τ → ℤ,
      (∀ t, A *ᵥ P t = 0 ∧ Conformal (P t) x ∧ P t ≠ 0 ∧ IsMin A (P t)) ∧ ∑ t, P t = x := by
  obtain ⟨gs, hgs, hsum⟩ := decomp_min A x hx
  refine ⟨gs.length, gs.get, fun t => hgs _ (List.get_mem _ _), ?_⟩
  rw [← List.sum_ofFn, List.ofFn_get, hsum]
theorem coord_nonneg {ι : Type} [Fintype ι] (a : ℝ) (x α l : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hl0 : ∀ i, 0 ≤ l i) (hl1 : ∀ i, l i ≤ α i) (hl2 : ∀ i, α i ≤ l i + 1)
    (ha : a = ∑ i, α i * x i) :
    0 ≤ a - ∑ i, l i * x i ∧ a - ∑ i, l i * x i ≤ a ∧ a - ∑ i, l i * x i ≤ ∑ i, x i ∧
      ∀ i, l i * x i ≤ a := by
  have e : a - ∑ i, l i * x i = ∑ i, (α i - l i) * x i := by
    rw [ha, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hl1 i]) (hx i)
  · have : 0 ≤ ∑ i, l i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hl0 i) (hx i)
    linarith
  · rw [e]; exact Finset.sum_le_sum fun i _ => by nlinarith [hl2 i, hx i]
  · intro i; rw [ha]
    calc l i * x i ≤ α i * x i := mul_le_mul_of_nonneg_right (hl1 i) (hx i)
      _ ≤ ∑ i, α i * x i := Finset.single_le_sum (f := fun i => α i * x i)
          (fun i _ => mul_nonneg (le_trans (hl0 i) (hl1 i)) (hx i)) (Finset.mem_univ i)
theorem coord_int {ι : Type} [Fintype ι] (H : ℤ) (p : ι → ℤ) (α : ι → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, (0 ≤ p i ∧ p i ≤ H) ∨ (H ≤ p i ∧ p i ≤ 0))
    (hH : (H : ℝ) = ∑ i, α i * (p i : ℝ)) (r : ℤ)
    (hr : r = H - ∑ i, ((⌊α i⌋₊ : ℕ) : ℤ) * p i) :
    (∀ i, (0 ≤ ((⌊α i⌋₊ : ℕ) : ℤ) * p i ∧ ((⌊α i⌋₊ : ℕ) : ℤ) * p i ≤ H) ∨
        (H ≤ ((⌊α i⌋₊ : ℕ) : ℤ) * p i ∧ ((⌊α i⌋₊ : ℕ) : ℤ) * p i ≤ 0)) ∧
      ((0 ≤ r ∧ r ≤ H) ∨ (H ≤ r ∧ r ≤ 0)) ∧ |r| ≤ ∑ i, |p i| := by
  have hrR : (r : ℝ) = H - ∑ i, ((⌊α i⌋₊ : ℕ) : ℝ) * (p i : ℝ) := by rw [hr]; push_cast; rfl
  rcases le_or_gt 0 H with h0 | h0
  · have hp0 : ∀ i, 0 ≤ p i := fun i => by rcases hp i with h | h <;> omega
    obtain ⟨c1, c2, c3, c4⟩ := coord_nonneg (H : ℝ) (fun i => (p i : ℝ)) α
      (fun i => ((⌊α i⌋₊ : ℕ) : ℝ)) (fun i => by exact_mod_cast hp0 i) (fun i => Nat.cast_nonneg _)
      (fun i => Nat.floor_le (hα i)) (fun i => (Nat.lt_floor_add_one (α i)).le) hH
    rw [← hrR] at c1 c2 c3
    have r0 : 0 ≤ r := by exact_mod_cast c1
    refine ⟨fun i => Or.inl ⟨mul_nonneg (Nat.cast_nonneg _) (hp0 i), ?_⟩,
      Or.inl ⟨r0, by exact_mod_cast c2⟩, ?_⟩
    · have := c4 i; exact_mod_cast this
    · rw [abs_of_nonneg r0]
      have : (r : ℝ) ≤ ((∑ i, p i : ℤ) : ℝ) := by push_cast; exact c3
      have h' : r ≤ ∑ i, p i := by exact_mod_cast this
      calc r ≤ ∑ i, p i := h'
        _ = ∑ i, |p i| := Finset.sum_congr rfl fun i _ => (abs_of_nonneg (hp0 i)).symm
  · have hp0 : ∀ i, p i ≤ 0 := fun i => by rcases hp i with h | h <;> omega
    have hH' : -(H : ℝ) = ∑ i, α i * (-(p i : ℝ)) := by
      rw [hH, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨c1, c2, c3, c4⟩ := coord_nonneg (-(H : ℝ)) (fun i => -(p i : ℝ)) α
      (fun i => ((⌊α i⌋₊ : ℕ) : ℝ)) (fun i => by have := hp0 i; simp only [Left.nonneg_neg_iff]; exact_mod_cast this)
      (fun i => Nat.cast_nonneg _)
      (fun i => Nat.floor_le (hα i)) (fun i => (Nat.lt_floor_add_one (α i)).le) hH'
    have e : -(H : ℝ) - ∑ i, ((⌊α i⌋₊ : ℕ) : ℝ) * -(p i : ℝ) = -(r : ℝ) := by
      rw [hrR]; simp only [mul_neg, Finset.sum_neg_distrib]; ring
    rw [e] at c1 c2 c3
    have r0 : r ≤ 0 := by
      have : (r : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    refine ⟨fun i => Or.inr ⟨?_, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hp0 i)⟩,
      Or.inr ⟨?_, r0⟩, ?_⟩
    · have := c4 i
      have : (H : ℝ) ≤ ((⌊α i⌋₊ : ℕ) : ℝ) * (p i : ℝ) := by simp only [mul_neg] at this; linarith
      exact_mod_cast this
    · have : (H : ℝ) ≤ r := by linarith
      exact_mod_cast this
    · rw [abs_of_nonpos r0]
      have : (-r : ℝ) ≤ ((∑ i, -p i : ℤ) : ℝ) := by push_cast; exact c3
      have h' : -r ≤ ∑ i, -p i := by exact_mod_cast this
      calc -r ≤ ∑ i, -p i := h'
        _ = ∑ i, |p i| := Finset.sum_congr rfl fun i _ => (abs_of_nonpos (hp0 i)).symm
theorem card_le_l1 {V : Type} [Fintype V] {m : ℕ} (r : V → ℤ) (R : Fin m → V → ℤ)
    (hc : ∀ t, Conformal (R t) r) (hne : ∀ t, R t ≠ 0) (hs : ∑ t, R t = r) :
    (m : ℤ) ≤ l1 r := by
  have habs : ∀ j, |r j| = ∑ t, |R t j| := by
    intro j
    have hrj : r j = ∑ t, R t j := by rw [← hs, Finset.sum_apply]
    rcases le_or_gt 0 (r j) with h0 | h0
    · have : ∀ t, 0 ≤ R t j := fun t => by have := (conf_iff' _ _).mp (hc t) j; omega
      rw [abs_of_nonneg h0, hrj]
      exact Finset.sum_congr rfl fun t _ => (abs_of_nonneg (this t)).symm
    · have : ∀ t, R t j ≤ 0 := fun t => by have := (conf_iff' _ _).mp (hc t) j; omega
      rw [abs_of_neg h0, hrj, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => (abs_of_nonpos (this t)).symm
  have hl : l1 r = ∑ t, l1 (R t) := by
    simp only [l1, habs]; exact Finset.sum_comm
  have h1 : ∀ t, 1 ≤ l1 (R t) := by
    intro t
    obtain ⟨j, hj⟩ : ∃ j, R t j ≠ 0 := by
      by_contra hh; push Not at hh; exact hne t (funext hh)
    have : 1 ≤ |R t j| := Int.one_le_abs hj
    exact le_trans this (Finset.single_le_sum (f := fun j => |R t j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  rw [hl]
  calc (m : ℤ) = ∑ t : Fin m, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ => h1 t
theorem terms {ρ V : Type} [Fintype V] [DecidableEq V] (A : Matrix ρ V ℤ) (G : ℕ)
    (hG : ∀ g, A *ᵥ g = 0 → g ≠ 0 → IsMin A g → l1 g ≤ G) (h : V → ℤ) (hh : A *ᵥ h = 0) :
    ∃ (S : Type) (_ : Fintype S) (μ : S → ℕ) (g : S → V → ℤ),
      (Fintype.card S : ℤ) ≤ (Fintype.card V : ℤ) * ((G : ℤ) + 1) ∧
      ∑ s, (μ s : ℤ) • g s = h ∧
      (∀ s, Conformal ((μ s : ℤ) • g s) h) ∧ (∀ s, g s ≠ 0 ∧ A *ᵥ g s = 0 ∧ l1 (g s) ≤ G) := by
  classical
  obtain ⟨m, P, hP, hPs⟩ := decomp_fin A h hh
  obtain ⟨ι, hι, q, α, hcard, hα, hrep⟩ :=
    cara h P (fun t => (hP t).2.1) (fun t => (hP t).2.2.1) hPs
  let lam : ι → ℕ := fun i => ⌊α i⌋₊
  let r : V → ℤ := h - ∑ i, (lam i : ℤ) • P (q i)
  have hcoord : ∀ j, _ := fun j => coord_int (h j) (fun i => P (q i) j) α hα
    (fun i => (conf_iff' _ _).mp (hP (q i)).2.1 j) (hrep j) (r j)
    (by simp [r, Finset.sum_apply, lam])
  have hconfl : ∀ i, Conformal ((lam i : ℤ) • P (q i)) h := by
    intro i; rw [conf_iff']; intro j
    simpa [lam] using (hcoord j).1 i
  have hrconf : Conformal r h := by
    rw [conf_iff']; intro j; exact (hcoord j).2.1
  have hAr : A *ᵥ r = 0 := by
    simp only [r, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, hh, (hP _).1,
      smul_zero, Finset.sum_const_zero, sub_zero]
  have hl1r : l1 r ≤ (Fintype.card ι : ℤ) * G := by
    calc l1 r = ∑ j, |r j| := rfl
      _ ≤ ∑ j, ∑ i, |P (q i) j| := Finset.sum_le_sum fun j _ => (hcoord j).2.2
      _ = ∑ i, l1 (P (q i)) := Finset.sum_comm
      _ ≤ ∑ _i : ι, (G : ℤ) := Finset.sum_le_sum fun i _ =>
          hG _ (hP (q i)).1 (hP (q i)).2.2.1 (hP (q i)).2.2.2
      _ = (Fintype.card ι : ℤ) * G := by simp
  obtain ⟨m2, R, hR, hRs⟩ := decomp_fin A r hAr
  have hm2 : (m2 : ℤ) ≤ l1 r :=
    card_le_l1 r R (fun t => (hR t).2.1) (fun t => (hR t).2.2.1) hRs
  refine ⟨ι ⊕ Fin m2, inferInstance, Sum.elim lam (fun _ => 1), Sum.elim (fun i => P (q i)) R,
    ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin]
    have : (Fintype.card ι : ℤ) ≤ Fintype.card V := by exact_mod_cast hcard
    push_cast
    nlinarith
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_one, one_smul, hRs, r]
    abel
  · rintro (i | t)
    · exact hconfl i
    · simp only [Sum.elim_inr, Nat.cast_one, one_smul]
      exact conf_trans (hR t).2.1 hrconf
  · rintro (i | t)
    · exact ⟨(hP (q i)).2.2.1, (hP (q i)).1, hG _ (hP (q i)).1 (hP (q i)).2.2.1 (hP (q i)).2.2.2⟩
    · exact ⟨(hR t).2.2.1, (hR t).1, hG _ (hR t).1 (hR t).2.2.1 (hR t).2.2.2⟩
theorem select {V S : Type} [Fintype V] [Fintype S] (c h : V → ℤ) (μ : S → ℕ)
    (g : S → V → ℤ) (hsum : ∑ s, (μ s : ℤ) • g s = h) (hconf : ∀ s, Conformal ((μ s : ℤ) • g s) h)
    (hne : ∀ s, g s ≠ 0) (L : ℤ) (hL : (Fintype.card S : ℤ) ≤ L) (hneg : ∑ v, c v * h v < 0) :
    ∃ s, ∃ j : ℕ, Conformal ((2 : ℤ) ^ j • g s) h ∧ (∃ v, (2 : ℤ) ^ j ≤ |h v|) ∧
      (2 * L) * ((2 : ℤ) ^ j * ∑ v, c v * g s v) ≤ ∑ v, c v * h v := by
  classical
  have key : ∑ v, c v * h v = ∑ s, (μ s : ℤ) * ∑ v, c v * g s v := by
    rw [← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [key] at hneg; simp at hneg
  have hcpos : (0 : ℤ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, -, hs1⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun s => (Fintype.card S : ℤ) * ((μ s : ℤ) * ∑ v, c v * g s v))
    (g := fun _ => ∑ v, c v * h v) (by
      rw [← Finset.mul_sum, ← key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  set F := ∑ v, c v * g s v with hF
  set C := ∑ v, c v * h v with hC
  have hμF : (μ s : ℤ) * F < 0 := by
    by_contra hh; push Not at hh
    have := mul_nonneg hcpos.le hh
    linarith
  have hμ0 : μ s ≠ 0 := by
    intro h0; rw [h0] at hμF; simp at hμF
  have hFneg : F < 0 := by
    by_contra hh; push Not at hh
    have := mul_nonneg (Nat.cast_nonneg (μ s) : (0 : ℤ) ≤ μ s) hh
    linarith
  refine ⟨s, Nat.log 2 (μ s), ?_, ?_, ?_⟩
  · have h2j : 2 ^ Nat.log 2 (μ s) ≤ μ s := Nat.pow_log_le_self 2 hμ0
    have h2jz : (2 : ℤ) ^ Nat.log 2 (μ s) ≤ μ s := by exact_mod_cast h2j
    refine conf_trans ?_ (hconf s)
    rw [conf_iff']; intro v
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt 0 (g s v) with hx | hx
    · exact Or.inl ⟨mul_nonneg (by positivity) hx, mul_le_mul_of_nonneg_right h2jz hx⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_right h2jz hx.le,
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le⟩
  · have h2j : 2 ^ Nat.log 2 (μ s) ≤ μ s := Nat.pow_log_le_self 2 hμ0
    have h2jz : (2 : ℤ) ^ Nat.log 2 (μ s) ≤ μ s := by exact_mod_cast h2j
    obtain ⟨v, hv⟩ : ∃ v, g s v ≠ 0 := by
      by_contra hh; push Not at hh; exact hne s (funext hh)
    refine ⟨v, ?_⟩
    have hc := (conf_iff' _ _).mp (hconf s) v
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    have h1 : (μ s : ℤ) ≤ |(μ s : ℤ) * g s v| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Int.one_le_abs hv)
    have h2 : |(μ s : ℤ) * g s v| ≤ |h v| := by
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_of_nonneg a, abs_of_nonneg (le_trans a b)]; exact b
      · rw [abs_of_nonpos b, abs_of_nonpos (le_trans a b)]; linarith
    linarith
  · have hlt : μ s < 2 ^ (Nat.log 2 (μ s) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hltz : (μ s : ℤ) < 2 * 2 ^ Nat.log 2 (μ s) := by
      have : ((μ s : ℕ) : ℤ) < ((2 ^ (Nat.log 2 (μ s) + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at this; rw [pow_succ] at this; linarith
    have a1 : (2 * 2 ^ Nat.log 2 (μ s) : ℤ) * F ≤ (μ s : ℤ) * F :=
      mul_le_mul_of_nonpos_right hltz.le hFneg.le
    have hL0 : 0 ≤ L := le_trans hcpos.le hL
    have a2 := mul_le_mul_of_nonneg_left a1 hL0
    have a3 : L * ((μ s : ℤ) * F) ≤ (Fintype.card S : ℤ) * ((μ s : ℤ) * F) :=
      mul_le_mul_of_nonpos_right hL hμF.le
    nlinarith
end FourBlockIP350.NF.Gen
namespace FourBlockIP350.NF
open FourBlockIP350.Main Matrix FourBlockIP350.NF.Gen
open scoped BigOperators
theorem augment_aux {K n Δ : ℕ} (I : BoundedNFold K n) (hQ : I.blocks.Bounded Δ)
    (z w : LocalCol K n → ℤ) (hz : Feasible I.program z) (hw : Feasible I.program w)
    (hlt : Objective I.program w < Objective I.program z) :
    ∃ j : ℕ, ∃ g : LocalCol K n → ℤ,
      l1 g ≤ graverBound K Δ ∧ I.blocks.matrix.mulVec g = 0 ∧
      Feasible I.program (z + ((2 : ℤ) ^ j) • g) ∧
      (∃ c, (2 : ℤ) ^ j ≤ |w c - z c|) ∧
      (2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1)) * ((2 : ℤ) ^ j * ∑ c, I.c c * g c)
        ≤ Objective I.program w - Objective I.program z := by
  classical
  have hG : ∀ g, I.blocks.matrix *ᵥ g = 0 → g ≠ 0 → IsMin I.blocks.matrix g →
      l1 g ≤ (graverBound K Δ : ℤ) := fun g hg hne hmin => graver_l1 I.blocks hQ g hg hne hmin
  have hzA : I.blocks.matrix *ᵥ z = I.b := hz.1
  have hwA : I.blocks.matrix *ᵥ w = I.b := hw.1
  have hb : I.blocks.matrix *ᵥ (w - z) = 0 := by rw [Matrix.mulVec_sub, hzA, hwA, sub_self]
  obtain ⟨S, hS, μ, g, hcard, hsum, hconf, hprop⟩ := terms I.blocks.matrix (graverBound K Δ) hG (w - z) hb
  have hobj : Objective I.program w - Objective I.program z = ∑ v, I.c v * (w - z) v := by
    unfold Objective BoundedNFold.program
    simp [mul_sub, Finset.sum_sub_distrib]
  have hneg : ∑ v, I.c v * (w - z) v < 0 := by rw [← hobj]; linarith
  have hV : Fintype.card (LocalCol K n) = n * K := by simp
  rw [hV] at hcard
  obtain ⟨s, j, hc2, hv, hineq⟩ := select I.c (w - z) μ g hsum hconf (fun s => (hprop s).1)
    (((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1)) hcard hneg
  refine ⟨j, g s, (hprop s).2.2, (hprop s).2.1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show I.blocks.matrix *ᵥ (z + (2 : ℤ) ^ j • g s) = I.b
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, (hprop s).2.1, hzA, smul_zero, add_zero]
  · intro v a ha
    have ha' : I.lower v = a := Option.some.inj ha
    have h1 := hz.2.1 v a ha
    have h2 := hw.2.1 v a ha
    have hy := (conf_iff' _ _).mp hc2 v
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hy ⊢
    generalize (2 : ℤ) ^ j * g s v = y at hy ⊢
    omega
  · intro v a ha
    have h1 := hz.2.2 v a ha
    have h2 := hw.2.2 v a ha
    have hy := (conf_iff' _ _).mp hc2 v
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hy ⊢
    generalize (2 : ℤ) ^ j * g s v = y at hy ⊢
    omega
  · simpa using hv
  · rw [hobj]
    calc (2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1)) * ((2 : ℤ) ^ j * ∑ c, I.c c * g s c)
        = (2 * (((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1))) *
            ((2 : ℤ) ^ j * ∑ c, I.c c * g s c) := by ring
      _ ≤ _ := hineq
end FourBlockIP350.NF

open FourBlockIP350.Main FourBlockIP350.NF in
theorem solution {K n Δ : ℕ} (I : BoundedNFold K n) (hQ : I.blocks.Bounded Δ)
    (z w : LocalCol K n → ℤ) (hz : Feasible I.program z) (hw : Feasible I.program w)
    (hlt : Objective I.program w < Objective I.program z) :
    ∃ j : ℕ, ∃ g : LocalCol K n → ℤ,
      l1 g ≤ graverBound K Δ ∧ I.blocks.matrix.mulVec g = 0 ∧
      Feasible I.program (z + ((2 : ℤ) ^ j) • g) ∧
      (∃ c, (2 : ℤ) ^ j ≤ |w c - z c|) ∧
      (2 * ((n * K : ℕ) : ℤ) * ((graverBound K Δ : ℤ) + 1)) * ((2 : ℤ) ^ j * ∑ c, I.c c * g c)
        ≤ Objective I.program w - Objective I.program z :=
  FourBlockIP350.NF.augment_aux I hQ z w hz hw hlt
