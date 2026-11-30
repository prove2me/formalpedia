-- Prove2me | solution 1 for exists_adapted_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:51.827545+00:00
-- url     : https://prove2.me/submissions/1610e625-be7c-43e3-89a6-d2a1ae1e49f4

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d5.hex_c4.Thm_re_inner_eq_sum_of_eigenbasis
public import Theorems.hex_9e.hex_06.Thm_le_eigenvalues_of_subspace
public import Theorems.hex_86.hex_c3.Thm_eigenvalues_le_of_subspace
public import Theorems.hex_ea.hex_ff.Thm_finrank_obSpan
public import Theorems.hex_5e.hex_61.Thm_inner_eq_zero_of_mem_obSpan
public import Theorems.hex_a7.hex_eb.Thm_exists_gap
public import Theorems.hex_cc.hex_1d.Thm_apply_blockProj
public import Theorems.hex_65.hex_57.Thm_blockProj_apply
public import Theorems.hex_9a.hex_a9.Thm_sum_blockProj
public import Theorems.hex_60.hex_1c.Thm_blockProj_isSymmetric
public import Theorems.hex_23.hex_d1.Thm_pinch_isSymmetric
public import Theorems.hex_62.hex_69.Thm_blockProj_pinch
public import Theorems.hex_cb.hex_8f.Thm_pinch_blockProj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T₀ : F →ₗ[ℂ] F} (hT : T₀.IsSymmetric) (hn : finrank ℂ F = n)
theorem _root_.solution {D : F →ₗ[ℂ] F} (hD : D.IsSymmetric) :
    ∃ u : OrthonormalBasis (Fin n) ℂ F,
      (∀ k, T₀ (u k) = (hT.eigenvalues hn k : ℂ) • u k) ∧
      (∀ j k, hT.eigenvalues hn j = hT.eigenvalues hn k → j ≠ k → ⟪u j, D (u k)⟫_ℂ = 0) ∧
      (∀ j k, hT.eigenvalues hn j = hT.eigenvalues hn k → j ≤ k →
        RCLike.re ⟪u k, D (u k)⟫_ℂ ≤ RCLike.re ⟪u j, D (u j)⟫_ℂ) := by
  classical
  set ν := hT.eigenvalues hn with hν
  set Vals := Finset.univ.image ν
  obtain ⟨g, hg, hgap⟩ := exists_gap ν
  set Pc := pinch hT hn D
  have hPc : Pc.IsSymmetric := pinch_isSymmetric hT hn hD
  set C := ‖LinearMap.toContinuousLinearMap Pc‖
  have hC : 0 ≤ C := norm_nonneg _
  have hbP : ∀ w ∈ Vals, ∀ x, blockProj hT hn w (Pc x) =
      blockProj hT hn w (D (blockProj hT hn w x)) := fun w hw x => blockProj_pinch hT hn D hw x
  have hPb : ∀ w ∈ Vals, ∀ x, Pc (blockProj hT hn w x) =
      blockProj hT hn w (D (blockProj hT hn w x)) := fun w hw x => pinch_blockProj hT hn D hw x
  have hPcb : ∀ x, ‖Pc x‖ ≤ C * ‖x‖ := fun x =>
    (LinearMap.toContinuousLinearMap Pc).le_opNorm x
  set ε : ℝ := g / (4 * (C + 1))
  have hε : 0 < ε := by positivity
  have hεC : 2 * (ε * C) < g := by
    have : ε * C ≤ g / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set M : F →ₗ[ℂ] F := T₀ + (ε : ℂ) • Pc
  have hM : M.IsSymmetric := by
    intro x y
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right]
    rw [hT x y, hPc x y]
    simp
  -- every eigenvector of `M` lies in a single eigenspace of `T₀`
  have key : ∀ (m : ℝ) (x : F), x ≠ 0 → M x = (m : ℂ) • x →
      ∃ w ∈ Vals, blockProj hT hn w x = x ∧ |m - w| ≤ ε * C ∧
        Pc x = (((m - w) / ε : ℝ) : ℂ) • x := by
    intro m x hx0 hMx
    have hblock : ∀ w ∈ Vals, (ε : ℂ) • Pc (blockProj hT hn w x) =
        ((m - w : ℝ) : ℂ) • blockProj hT hn w x := by
      intro w hw
      have h1 : blockProj hT hn w (M x) = (m : ℂ) • blockProj hT hn w x := by
        rw [hMx, map_smul]
      simp only [M, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        blockProj_apply, hbP w hw] at h1
      rw [hPb w hw]
      rw [show ((m - w : ℝ) : ℂ) • blockProj hT hn w x =
        (m : ℂ) • blockProj hT hn w x - (w : ℂ) • blockProj hT hn w x by
          rw [← sub_smul]; push_cast; rfl]
      rw [← h1]; abel
    have hbound : ∀ w ∈ Vals, blockProj hT hn w x ≠ 0 → |m - w| ≤ ε * C := by
      intro w hw hne
      have h := congr_arg norm (hblock w hw)
      rw [norm_smul, norm_smul] at h
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] at h
      have hpos : 0 < ‖blockProj hT hn w x‖ := norm_pos_iff.mpr hne
      have : |m - w| * ‖blockProj hT hn w x‖ ≤ ε * C * ‖blockProj hT hn w x‖ := by
        rw [← h, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hPcb _) hε.le
      exact le_of_mul_le_mul_right this hpos
    obtain ⟨w₀, hw₀, hne₀⟩ : ∃ w ∈ Vals, blockProj hT hn w x ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx0
      rw [← sum_blockProj hT hn x]
      exact Finset.sum_eq_zero h
    have hzero : ∀ w ∈ Vals, w ≠ w₀ → blockProj hT hn w x = 0 := by
      intro w hw hww₀
      by_contra hne
      have h1 := hbound w hw hne
      have h2 := hbound w₀ hw₀ hne₀
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hw₀
      have h3 := hgap i i₀ hww₀
      have : |ν i - ν i₀| ≤ 2 * (ε * C) := by
        calc |ν i - ν i₀| = |(m - ν i₀) - (m - ν i)| := by ring_nf
          _ ≤ |m - ν i₀| + |m - ν i| := abs_sub _ _
          _ ≤ 2 * (ε * C) := by linarith
      linarith
    have hx : blockProj hT hn w₀ x = x := by
      conv_rhs => rw [← sum_blockProj hT hn x]
      rw [Finset.sum_eq_single w₀ (fun w hw hne => hzero w hw hne) (fun h => absurd hw₀ h)]
    refine ⟨w₀, hw₀, hx, hbound w₀ hw₀ hne₀, ?_⟩
    have h := hblock w₀ hw₀
    rw [hx] at h
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    calc Pc x = (ε : ℂ)⁻¹ • ((ε : ℂ) • Pc x) := by rw [smul_smul, inv_mul_cancel₀ hε', one_smul]
      _ = _ := by rw [h, smul_smul]; congr 1; push_cast; field_simp
  -- the eigenbasis of `M`
  set u := hM.eigenvectorBasis hn
  set m := hM.eigenvalues hn
  have hu : ∀ k, M (u k) = (m k : ℂ) • u k := fun k => by simp [u, m]
  have hu0 : ∀ k, u k ≠ 0 := fun k => u.orthonormal.ne_zero k
  choose w hwV hwP hwb hwPc using fun k => key (m k) (u k) (hu0 k) (hu k)
  have hTu : ∀ k, T₀ (u k) = (w k : ℂ) • u k := fun k => by
    rw [← hwP k, apply_blockProj, hwP k]
  -- `w` is antitone
  have hwanti : ∀ j k, j ≤ k → w k ≤ w j := by
    intro j k hjk
    by_contra hlt
    push_neg at hlt
    have hm := hM.eigenvalues_antitone hn hjk
    have h1 := hwb j
    have h2 := hwb k
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hwV j)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp (hwV k)
    have h3 := hgap i' i (by rw [hi, hi']; exact hlt.ne')
    rw [hi, hi', abs_of_pos (by linarith)] at h3
    rw [abs_le] at h1 h2
    have : m k ≤ m j := hm
    linarith
  -- `w = ν` by Courant–Fischer
  have hwν : ∀ k, w k = ν k := by
    intro k
    apply le_antisymm
    · refine le_eigenvalues_of_subspace hT hn k (obSpan u (Finset.Iic k))
        (by rw [finrank_obSpan, Fin.card_Iic]; omega) _ fun x hx => ?_
      rw [re_inner_eq_sum_of_eigenbasis hT u w hTu x, ← u.sum_sq_norm_inner_right x,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ Finset.Iic k
      · exact mul_le_mul_of_nonneg_right (hwanti j k (Finset.mem_Iic.mp hj)) (by positivity)
      · simp [inner_eq_zero_of_mem_obSpan u _ hx hj]
    · refine eigenvalues_le_of_subspace hT hn k (obSpan u (Finset.Ici k))
        (by rw [finrank_obSpan, Fin.card_Ici]) _ fun x hx => ?_
      rw [re_inner_eq_sum_of_eigenbasis hT u w hTu x, ← u.sum_sq_norm_inner_right x,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ Finset.Ici k
      · exact mul_le_mul_of_nonneg_right (hwanti k j (Finset.mem_Ici.mp hj)) (by positivity)
      · simp [inner_eq_zero_of_mem_obSpan u _ hx hj]
  -- inner products with `D` inside a block
  have hDblock : ∀ j k, w j = w k → ⟪u j, D (u k)⟫_ℂ =
      (((m k - w k) / ε : ℝ) : ℂ) * ⟪u j, u k⟫_ℂ := by
    intro j k hjk
    have e1 : ⟪u j, D (u k)⟫_ℂ = ⟪u j, Pc (u k)⟫_ℂ := by
      conv_lhs => rw [← hwP j, ← hwP k]
      rw [hjk, blockProj_isSymmetric, ← hPb _ (hwV k), hwP k]
    rw [e1, hwPc k, inner_smul_right]
  refine ⟨u, fun k => by rw [hTu, hwν], fun j k hjk hne => ?_, fun j k hjk hle => ?_⟩
  · rw [hDblock j k (by rw [hwν, hwν, hjk]), u.orthonormal.2 hne, mul_zero]
  · have hw : w j = w k := by rw [hwν, hwν, hjk]
    rw [hDblock k k rfl, hDblock j j rfl]
    have e : ∀ i, RCLike.re ((((m i - w i) / ε : ℝ) : ℂ) * ⟪u i, u i⟫_ℂ) = (m i - w i) / ε := by
      intro i; rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp
    rw [e, e, hw]
    have hm := hM.eigenvalues_antitone hn hle
    exact div_le_div_of_nonneg_right (by linarith) hε.le
