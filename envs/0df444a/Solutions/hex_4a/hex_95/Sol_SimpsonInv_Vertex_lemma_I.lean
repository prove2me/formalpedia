-- Prove2me | solution 1 for SimpsonInv.Vertex.lemma_I
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-10-12T22:50:28.055083+00:00
-- url     : https://prove2.me/submissions/c30d4b77-d936-4f22-8745-cd75de89dc88

import Mathlib
import Definitions.hex_48.hex_4c.Def_SimpsonInv_Vertex_Setting



namespace SimpsonInv.Vertex

lemma sv_ext_affine {m : ℕ} (S0 Sn a b : ℝ) (hab : a + b = 1) (x y : Fin m → ℝ) (i : ℕ) :
    extVec S0 Sn (a • x + b • y) i = a * extVec S0 Sn x i + b * extVec S0 Sn y i := by
  unfold extVec
  split_ifs
  · linear_combination (-S0) * hab
  · simp
  · linear_combination (-Sn) * hab

lemma sv_rad_affine {m : ℕ} (T : ℕ → ℝ) (S0 Sn a b : ℝ) (hab : a + b = 1) (x y : Fin m → ℝ) (i : ℕ) :
    radicand T S0 Sn (a • x + b • y) i
      = a * radicand T S0 Sn x i + b * radicand T S0 Sn y i := by
  unfold radicand
  rw [sv_ext_affine S0 Sn a b hab, sv_ext_affine S0 Sn a b hab]
  linear_combination (-(T i)) * hab

lemma sv_ext_cont {m : ℕ} (S0 Sn : ℝ) (i : ℕ) : Continuous (fun S : Fin m → ℝ => extVec S0 Sn S i) := by
  unfold extVec
  split_ifs <;> fun_prop

lemma sv_rad_cont {m : ℕ} (T : ℕ → ℝ) (S0 Sn : ℝ) (i : ℕ) :
    Continuous (fun S : Fin m → ℝ => radicand T S0 Sn S i) := by
  unfold radicand
  exact ((sv_ext_cont S0 Sn _).sub (sv_ext_cont S0 Sn _)).add continuous_const

lemma sv_convex {m : ℕ} (T : ℕ → ℝ) (S0 Sn : ℝ) : Convex ℝ (dom (m := m) T S0 Sn) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · rw [sv_rad_affine T S0 Sn a b hab]
    exact add_nonneg (mul_nonneg ha (hx.2 i hi)) (mul_nonneg hb (hy.2 i hi))

lemma sv_closed {m : ℕ} (T : ℕ → ℝ) (S0 Sn : ℝ) : IsClosed (dom (m := m) T S0 Sn) := by
  have : dom (m := m) T S0 Sn = (⋂ j : Fin m, {S : Fin m → ℝ | 0 ≤ S j}) ∩
      ⋂ i ∈ Finset.Icc 1 (m + 1), {S : Fin m → ℝ | 0 ≤ radicand T S0 Sn S i} := by
    ext S; simp [dom]
  rw [this]
  exact IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j))
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (sv_rad_cont T S0 Sn i))

lemma sv_ext_bound {m : ℕ} (T : ℕ → ℝ) (S0 Sn : ℝ) (S : Fin m → ℝ) (hS : S ∈ dom (m := m) T S0 Sn) :
    ∀ i, i ≤ m → extVec S0 Sn S i ≤ S0 + ∑ k ∈ Finset.Icc 1 i, |T k| := by
  intro i
  induction i with
  | zero => intro _; simp [extVec]
  | succ n ih =>
    intro hn
    have h1 := hS.2 (n + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have h2 := ih (by omega)
    unfold radicand at h1
    simp only [Nat.add_sub_cancel] at h1
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := le_abs_self (T (n + 1))
    linarith

lemma sv_compact {m : ℕ} (T : ℕ → ℝ) (S0 Sn : ℝ) : IsCompact (dom (m := m) T S0 Sn) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin m → ℝ))
    (b := fun _ => |S0| + ∑ k ∈ Finset.Icc 1 (m + 1), |T k|)) (sv_closed T S0 Sn) ?_
  intro S hS
  refine ⟨fun j => hS.1 j, fun j => ?_⟩
  have h := sv_ext_bound T S0 Sn S hS (j.val + 1) (by omega)
  have e : extVec S0 Sn S (j.val + 1) = S j := by
    simp [extVec]
  rw [e] at h
  have hsub : ∑ k ∈ Finset.Icc 1 (j.val + 1), |T k| ≤ ∑ k ∈ Finset.Icc 1 (m + 1), |T k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
      (fun _ _ _ => abs_nonneg _)
  have := le_abs_self S0
  linarith

theorem dom_cc_core {m : ℕ} (T : ℕ → ℝ) (S0 Sn : ℝ) :
    Convex ℝ (dom (m := m) T S0 Sn) ∧ IsCompact (dom (m := m) T S0 Sn) :=
  ⟨sv_convex T S0 Sn, sv_compact T S0 Sn⟩

lemma sv_concave_gen {m : ℕ} (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (c S0 Sn : ℝ) (r T : ℕ → ℝ)
    (hr : ∀ i ∈ Finset.Icc 1 (m + 1), 0 ≤ r i) :
    ConcaveOn ℝ (dom (m := m) T S0 Sn) (fun S => c + ∑ i ∈ Finset.Icc 1 (m + 1), r i * φ (radicand T S0 Sn S i)) := by
  refine ⟨sv_convex T S0 Sn, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have e1 : a * (c + ∑ i ∈ Finset.Icc 1 (m + 1), r i * φ (radicand T S0 Sn x i)) +
      b * (c + ∑ i ∈ Finset.Icc 1 (m + 1), r i * φ (radicand T S0 Sn y i)) =
      c + ∑ i ∈ Finset.Icc 1 (m + 1), (a * (r i * φ (radicand T S0 Sn x i)) + b * (r i * φ (radicand T S0 Sn y i))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination c * hab
  rw [e1]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
  rw [sv_rad_affine T S0 Sn a b hab]
  have h := hφ.2 (show radicand T S0 Sn x i ∈ Set.Ici (0:ℝ) from hx.2 i hi)
    (show radicand T S0 Sn y i ∈ Set.Ici (0:ℝ) from hy.2 i hi) ha hb hab
  simp only [smul_eq_mul] at h
  calc a * (r i * φ (radicand T S0 Sn x i)) + b * (r i * φ (radicand T S0 Sn y i))
      = r i * (a * φ (radicand T S0 Sn x i) + b * φ (radicand T S0 Sn y i)) := by ring
    _ ≤ r i * φ (a * radicand T S0 Sn x i + b * radicand T S0 Sn y i) :=
        mul_le_mul_of_nonneg_left h (hr i hi)

theorem cost_concaveOn_core {m : ℕ} (c S0 Sn : ℝ) (r T : ℕ → ℝ)
    (hr : ∀ i ∈ Finset.Icc 1 (m + 1), 0 ≤ r i) :
    ConcaveOn ℝ (dom (m := m) T S0 Sn) (cost c r T S0 Sn) :=
  sv_concave_gen Real.sqrt Real.strictConcaveOn_sqrt.concaveOn c S0 Sn r T hr

lemma sv_cost_cont {m : ℕ} (c S0 Sn : ℝ) (r T : ℕ → ℝ) : Continuous (cost (m := m) c r T S0 Sn) := by
  unfold cost
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_sqrt.comp (sv_rad_cont T S0 Sn i)))

theorem exists_isMinOn_core {m : ℕ} (c S0 Sn : ℝ) (r T : ℕ → ℝ)
    (hD : (dom (m := m) T S0 Sn).Nonempty) :
    ∃ v ∈ dom (m := m) T S0 Sn, IsMinOn (cost c r T S0 Sn) (dom (m := m) T S0 Sn) v :=
  (sv_compact T S0 Sn).exists_isMinOn hD (sv_cost_cont c S0 Sn r T).continuousOn

lemma sv_bauer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (f : E → ℝ)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) (hf : ContinuousOn f K)
    (hc : ConcaveOn ℝ K f) : ∃ v ∈ K.extremePoints ℝ, IsMinOn f K v := by
  obtain ⟨m, hmK, hm⟩ := hK.exists_isMinOn hne hf
  have hcl : IsClosed (K ∩ f ⁻¹' Set.Iic (f m)) :=
    hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hMc : IsCompact (K ∩ f ⁻¹' Set.Iic (f m)) :=
    IsCompact.of_isClosed_subset hK hcl Set.inter_subset_left
  have hext : IsExtreme ℝ K (K ∩ f ⁻¹' Set.Iic (f m)) := by
    refine ⟨Set.inter_subset_left, ?_⟩
    intro x₁ hx₁ x₂ hx₂ x hx hseg
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hcon := hc.2 hx₁ hx₂ ha.le hb.le hab
    simp only [smul_eq_mul] at hcon
    have h1 : f m ≤ f x₁ := hm hx₁
    have h2 : f m ≤ f x₂ := hm hx₂
    have h3 : f (a • x₁ + b • x₂) ≤ f m := hx.2
    have hfm : a * f m + b * f m = f m := by rw [← add_mul, hab, one_mul]
    have key : a * (f x₁ - f m) + b * (f x₂ - f m) ≤ 0 := by linarith
    have h4 : f x₁ ≤ f m := by
      by_contra hcon'
      push Not at hcon'
      nlinarith [mul_pos ha (sub_pos.2 hcon'), mul_nonneg hb.le (sub_nonneg.2 h2)]
    have h5 : f x₂ ≤ f m := by
      by_contra hcon'
      push Not at hcon'
      nlinarith [mul_pos hb (sub_pos.2 hcon'), mul_nonneg ha.le (sub_nonneg.2 h1)]
    exact (show x₁ ∈ K ∩ f ⁻¹' Set.Iic (f m) from ⟨hx₁, h4⟩)
  obtain ⟨v, hv⟩ := hMc.extremePoints_nonempty ⟨m, Set.mem_inter hmK (show f m ≤ f m from le_rfl)⟩
  refine ⟨v, hext.extremePoints_subset_extremePoints hv, fun y hy => ?_⟩
  exact le_trans (show f v ≤ f m from hv.1.2) (show f m ≤ f y from hm hy)

theorem theorem_I_rpow_core {m : ℕ} (k c S0 Sn : ℝ) (r T : ℕ → ℝ)
    (hk : 1 / 2 ≤ k) (hk1 : k ≤ 1)
    (hr : ∀ i ∈ Finset.Icc 1 (m + 1), 0 < r i)
    (hD : (dom (m := m) T S0 Sn).Nonempty) :
    ∃ v ∈ Set.extremePoints ℝ (dom (m := m) T S0 Sn),
      IsMinOn (costPow k c r T S0 Sn) (dom (m := m) T S0 Sn) v := by
  have hcc := sv_concave_gen (fun x : ℝ => x ^ k) (Real.concaveOn_rpow (by linarith) hk1) c S0 Sn r T
    (fun i hi => (hr i hi).le)
  have hcont : Continuous (costPow (m := m) k c r T S0 Sn) := by
    unfold costPow
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp (sv_rad_cont T S0 Sn i)))
  exact sv_bauer (costPow k c r T S0 Sn) (sv_compact T S0 Sn) (sv_convex T S0 Sn) hD hcont.continuousOn hcc


lemma sv_ext_shift {m : ℕ} (S0 Sn t : ℝ) (v d : Fin m → ℝ) (i : ℕ) :
    extVec S0 Sn (v + t • d) i = extVec S0 Sn v i + t * extVec 0 0 d i := by
  unfold extVec
  split_ifs <;> simp

lemma sv_rad_shift {m : ℕ} (T : ℕ → ℝ) (S0 Sn t : ℝ) (v d : Fin m → ℝ) (i : ℕ) :
    radicand T S0 Sn (v + t • d) i
      = radicand T S0 Sn v i + t * (extVec 0 0 d (i - 1) - extVec 0 0 d i) := by
  unfold radicand
  rw [sv_ext_shift, sv_ext_shift]
  ring

lemma sv_strict_mid {m : ℕ} (c S0 Sn : ℝ) (r T : ℕ → ℝ)
    (hr : ∀ i ∈ Finset.Icc 1 (m + 1), 0 < r i) (x y : Fin m → ℝ)
    (hx : x ∈ dom (m := m) T S0 Sn) (hy : y ∈ dom (m := m) T S0 Sn) (i0 : ℕ)
    (hi0 : i0 ∈ Finset.Icc 1 (m + 1)) (hne : radicand T S0 Sn x i0 ≠ radicand T S0 Sn y i0) :
    (1 / 2 : ℝ) * cost c r T S0 Sn x + (1 / 2 : ℝ) * cost c r T S0 Sn y
      < cost c r T S0 Sn ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  unfold cost
  have e1 : (1 / 2 : ℝ) * (c + ∑ i ∈ Finset.Icc 1 (m + 1), r i * Real.sqrt (radicand T S0 Sn x i)) +
      (1 / 2 : ℝ) * (c + ∑ i ∈ Finset.Icc 1 (m + 1), r i * Real.sqrt (radicand T S0 Sn y i)) =
      c + ∑ i ∈ Finset.Icc 1 (m + 1), ((1 / 2 : ℝ) * (r i * Real.sqrt (radicand T S0 Sn x i)) + (1 / 2 : ℝ) * (r i * Real.sqrt (radicand T S0 Sn y i))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [e1]
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun i hi => ?_) ⟨i0, hi0, ?_⟩)
  · rw [sv_rad_affine T S0 Sn _ _ hab]
    have h := Real.strictConcaveOn_sqrt.concaveOn.2 (show radicand T S0 Sn x i ∈ Set.Ici (0:ℝ) from hx.2 i hi)
      (show radicand T S0 Sn y i ∈ Set.Ici (0:ℝ) from hy.2 i hi) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) hab
    simp only [smul_eq_mul] at h
    calc _ = r i * ((1/2) * Real.sqrt (radicand T S0 Sn x i) + (1/2) * Real.sqrt (radicand T S0 Sn y i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hr i hi).le
  · rw [sv_rad_affine T S0 Sn _ _ hab]
    have h := Real.strictConcaveOn_sqrt.2 (show radicand T S0 Sn x i0 ∈ Set.Ici (0:ℝ) from hx.2 i0 hi0)
      (show radicand T S0 Sn y i0 ∈ Set.Ici (0:ℝ) from hy.2 i0 hi0) hne (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) hab
    simp only [smul_eq_mul] at h
    calc _ = r i0 * ((1/2) * Real.sqrt (radicand T S0 Sn x i0) + (1/2) * Real.sqrt (radicand T S0 Sn y i0)) := by ring
      _ < _ := mul_lt_mul_of_pos_left h (hr i0 hi0)

theorem lemma_I_core {m : ℕ} (c S0 Sn : ℝ) (r T : ℕ → ℝ) (hm : 1 ≤ m)
    (hr : ∀ i ∈ Finset.Icc 1 (m + 1), 0 < r i) :
    ∀ v ∈ interior (dom (m := m) T S0 Sn),
      ¬ IsMinOn (cost c r T S0 Sn) (dom (m := m) T S0 Sn) v := by
  intro v hv hmin
  set d : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1 with hd
  have hcont : Continuous (fun t : ℝ => v + t • d) := by fun_prop
  have hnhds : dom (m := m) T S0 Sn ∈ nhds v := mem_interior_iff_mem_nhds.1 hv
  have hev : ∀ᶠ t in nhds (0:ℝ), v + t • d ∈ dom (m := m) T S0 Sn :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hx : v + (ε / 2) • d ∈ dom (m := m) T S0 Sn := hball (by simp [abs_of_pos hε]; linarith)
  have hy : v + (-(ε / 2)) • d ∈ dom (m := m) T S0 Sn := hball (by simp [abs_of_pos hε]; linarith)
  have hmid : (1 / 2 : ℝ) • (v + (ε / 2) • d) + (1 / 2 : ℝ) • (v + (-(ε / 2)) • d) = v := by
    ext k; simp; ring
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hd1 : extVec 0 0 d 1 = 1 := by
    simp [extVec, hd, show 1 ≤ m from hm]
  have hd0 : extVec 0 0 d 0 = 0 := by simp [extVec]
  have hne : radicand T S0 Sn (v + (ε / 2) • d) 1 ≠ radicand T S0 Sn (v + (-(ε / 2)) • d) 1 := by
    rw [sv_rad_shift, sv_rad_shift]
    simp only [Nat.sub_self, hd0, hd1]
    intro h; linarith
  have key := sv_strict_mid c S0 Sn r T hr _ _ hx hy 1 h1 hne
  rw [hmid] at key
  have a1 : cost c r T S0 Sn v ≤ cost c r T S0 Sn (v + (ε / 2) • d) := hmin hx
  have a2 : cost c r T S0 Sn v ≤ cost c r T S0 Sn (v + (-(ε / 2)) • d) := hmin hy
  linarith

end SimpsonInv.Vertex

open SimpsonInv.Vertex


theorem solution {m : ℕ} (c S0 Sn : ℝ) (r T : ℕ → ℝ) (hm : 1 ≤ m)
    (hr : ∀ i ∈ Finset.Icc 1 (m + 1), 0 < r i) :
    ∀ v ∈ interior (dom (m := m) T S0 Sn),
      ¬ IsMinOn (cost c r T S0 Sn) (dom (m := m) T S0 Sn) v := by
  exact lemma_I_core c S0 Sn r T hm hr
