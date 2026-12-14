-- Prove2me | solution 1 for HaagEntropic.eq_31
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:18:46.959717+00:00
-- url     : https://prove2.me/submissions/c9eed041-1561-4597-a055-9c9fcf0438ce

import Mathlib
import Definitions.hex_9d.hex_ab.Def_HaagEntropic_Setting

open HaagEntropic HollandsSanders.CFTBound
open scoped InnerProductSpace

namespace P2M_ac38728e

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear span map of a family of matrix units. -/
noncomputable def muMap (e : ι → ι → (H →L[ℂ] H)) (c : Matrix ι ι ℂ) : H →L[ℂ] H :=
  ∑ i, ∑ j, c i j • e i j

theorem mu_e_mul (e : ι → ι → (H →L[ℂ] H))
    (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0) (i j : ι) (d : Matrix ι ι ℂ) :
    e i j * muMap e d = ∑ l, d j l • e i l := by
  unfold muMap
  simp only [Finset.mul_sum, mul_smul_comm, he, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_ite_eq]
  simp

theorem muMap_mul (e : ι → ι → (H →L[ℂ] H))
    (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0) (c d : Matrix ι ι ℂ) :
    muMap e c * muMap e d = muMap e (c * d) := by
  rw [show muMap e c = ∑ i, ∑ j, c i j • e i j from rfl]
  simp only [Finset.sum_mul, smul_mul_assoc, mu_e_mul e he, Finset.smul_sum, smul_smul]
  unfold muMap
  simp only [Matrix.mul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem muMap_add (e : ι → ι → (H →L[ℂ] H)) (c d : Matrix ι ι ℂ) :
    muMap e (c + d) = muMap e c + muMap e d := by
  simp only [muMap, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem muMap_smul (e : ι → ι → (H →L[ℂ] H)) (r : ℂ) (c : Matrix ι ι ℂ) :
    muMap e (r • c) = r • muMap e c := by
  simp only [muMap, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem muMap_one (e : ι → ι → (H →L[ℂ] H)) (hsum : ∑ i, e i i = 1) :
    muMap e 1 = 1 := by
  simp only [muMap, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  simp

theorem muMap_star (e : ι → ι → (H →L[ℂ] H)) (hstar : ∀ i j, star (e i j) = e j i)
    (c : Matrix ι ι ℂ) : star (muMap e c) = muMap e (star c) := by
  simp only [muMap, star_sum, star_smul, hstar, Matrix.star_apply]
  rw [Finset.sum_comm]

end General

/-! ## Basic facts about a system of matrix units -/

section MU

variable {F : Set (H →L[ℂ] H)} {E : MatrixUnits H}

theorem iF_mul (hE : E.IsFor F) (i j k l : Fin E.k) :
    E.e i j * E.e k l = if j = k then E.e i l else 0 := hE.2.2.1 i j k l

theorem iF_star (hE : E.IsFor F) (i j : Fin E.k) : star (E.e i j) = E.e j i := hE.2.2.2.1 i j

theorem iF_sum (hE : E.IsFor F) : ∑ i, E.e i i = 1 := hE.2.2.2.2.1

theorem iF_li (hE : E.IsFor F) (c : Fin E.k → Fin E.k → ℂ)
    (h : (∑ i, ∑ j, c i j • E.e i j) = 0) : c = 0 := hE.2.1 c h

theorem iF_eq (hE : E.IsFor F) :
    F = {x | ∃ c : Fin E.k → Fin E.k → ℂ, x = ∑ i, ∑ j, c i j • E.e i j} := hE.2.2.2.2.2

theorem iF_mem (hE : E.IsFor F) (i j : Fin E.k) : E.e i j ∈ F := by
  rw [iF_eq hE]
  refine ⟨fun a b => if a = i ∧ b = j then 1 else 0, ?_⟩
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

theorem iF_ne_zero (hE : E.IsFor F) (i : Fin E.k) : E.e i i ≠ 0 := by
  intro h0
  have := iF_li hE (fun a b => if a = i ∧ b = i then 1 else 0) (by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simpa using h0
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; simp [ha]
    · simp)
  have h2 := congrFun (congrFun this i) i
  simp at h2

/-- An element commuting with all matrix units commutes with all of `F`. -/
theorem iF_comm_of_comm_e (hE : E.IsFor F) {z : H →L[ℂ] H}
    (hz : ∀ i j, z * E.e i j = E.e i j * z) : ∀ x ∈ F, z * x = x * z := by
  intro x hx
  rw [iF_eq hE] at hx
  obtain ⟨c, rfl⟩ := hx
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hz]

/-- The "amplification" `W X = ∑_k e_{k0} X e_{0k}` commutes with all matrix units. -/
noncomputable def amp (E : MatrixUnits H) (i₀ : Fin E.k) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k, E.e k i₀ * X * E.e i₀ k

theorem iF_amp_comm (hE : E.IsFor F) (i₀ : Fin E.k) (X : H →L[ℂ] H) (i j : Fin E.k) :
    amp E i₀ X * E.e i j = E.e i j * amp E i₀ X := by
  simp only [amp, Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ b, E.e b i₀ * X * E.e i₀ b * E.e i j = if b = i then E.e i i₀ * X * E.e i₀ j else 0 := by
    intro b
    rw [mul_assoc _ (E.e i₀ b), iF_mul hE]
    by_cases hb : b = i
    · subst hb; simp
    · simp [hb]
  have hR : ∀ b, E.e i j * (E.e b i₀ * X * E.e i₀ b) = if b = j then E.e i i₀ * X * E.e i₀ j else 0 := by
    intro b
    rw [← mul_assoc, ← mul_assoc, iF_mul hE]
    by_cases hb : b = j
    · subst hb; simp
    · simp [Ne.symm hb, hb]
  simp only [hL, hR, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Decomposition `y = ∑ e_{ij} y_{ij}` with `y_{ij} = ∑_k e_{ki} y e_{jk}`. -/
noncomputable def coef (E : MatrixUnits H) (y : H →L[ℂ] H) (i j : Fin E.k) : H →L[ℂ] H :=
  ∑ k, E.e k i * y * E.e j k

theorem iF_coef_comm (hE : E.IsFor F) (y : H →L[ℂ] H) (i j p q : Fin E.k) :
    E.e p q * coef E y i j = coef E y i j * E.e p q := by
  simp only [coef, Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ b, E.e p q * (E.e b i * y * E.e j b) = if b = q then E.e p i * y * E.e j q else 0 := by
    intro b
    rw [← mul_assoc, ← mul_assoc, iF_mul hE]
    by_cases hb : b = q
    · subst hb; simp
    · simp [Ne.symm hb, hb]
  have hR : ∀ b, E.e b i * y * E.e j b * E.e p q = if b = p then E.e p i * y * E.e j q else 0 := by
    intro b
    rw [mul_assoc _ (E.e j b), iF_mul hE]
    by_cases hb : b = p
    · subst hb; simp
    · simp [hb]
  simp only [hL, hR, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem iF_decomp (hE : E.IsFor F) (y : H →L[ℂ] H) :
    y = ∑ i, ∑ j, E.e i j * coef E y i j := by
  simp only [coef, Finset.mul_sum]
  have h1 : ∀ i j, ∑ k, E.e i j * (E.e k i * y * E.e j k) = E.e i i * y * E.e j j := by
    intro i j
    rw [Finset.sum_eq_single j]
    · rw [← mul_assoc, ← mul_assoc, iF_mul hE]
      simp
    · intro b _ hb
      rw [← mul_assoc, ← mul_assoc, iF_mul hE]
      simp [Ne.symm hb]
    · simp
  simp only [h1]
  calc y = (∑ i, E.e i i) * y * (∑ j, E.e j j) := by rw [iF_sum hE]; simp
    _ = ∑ i, ∑ j, E.e i i * y * E.e j j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

theorem iF_exists_vec (hE : E.IsFor F) (i : Fin E.k) : ∃ u : H, u ≠ 0 ∧ E.e i i u = u := by
  have h := iF_ne_zero hE i
  obtain ⟨x, hx⟩ : ∃ x, E.e i i x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (ContinuousLinearMap.ext hcon)
  refine ⟨E.e i i x, hx, ?_⟩
  rw [← ContinuousLinearMap.mul_apply, iF_mul hE]
  simp

theorem iF_exists_unit (hE : E.IsFor F) (i : Fin E.k) : ∃ u : H, ‖u‖ = 1 ∧ E.e i i u = u := by
  obtain ⟨u, hu0, hu⟩ := iF_exists_vec hE i
  refine ⟨(‖u‖⁻¹ : ℂ) • u, ?_, ?_⟩
  · rw [norm_smul]
    simp [hu0]
  · rw [map_smul, hu]

theorem iF_amp_mul_amp (hE : E.IsFor F) (i₀ : Fin E.k) (X Y : H →L[ℂ] H) :
    amp E i₀ X * amp E i₀ Y = amp E i₀ (X * E.e i₀ i₀ * Y) := by
  simp only [amp]
  rw [Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · have : E.e k i₀ * X * E.e i₀ k * (E.e k i₀ * Y * E.e i₀ k) =
        E.e k i₀ * X * (E.e i₀ k * E.e k i₀) * Y * E.e i₀ k := by
      simp only [mul_assoc]
    rw [this, iF_mul hE]
    simp only [if_true, mul_assoc]
  · intro b _ hb
    have : E.e k i₀ * X * E.e i₀ k * (E.e b i₀ * Y * E.e i₀ b) =
        E.e k i₀ * X * (E.e i₀ k * E.e b i₀) * Y * E.e i₀ b := by
      simp only [mul_assoc]
    rw [this, iF_mul hE]
    simp [Ne.symm hb]
  · simp

theorem iF_mul_amp (hE : E.IsFor F) (i₀ : Fin E.k) {x : H →L[ℂ] H}
    (hx : ∀ i j, x * E.e i j = E.e i j * x) (Y : H →L[ℂ] H) :
    x * amp E i₀ Y = amp E i₀ (x * Y) := by
  simp only [amp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← mul_assoc, hx]
  simp only [mul_assoc]

theorem iF_star_amp (hE : E.IsFor F) (i₀ : Fin E.k) (X : H →L[ℂ] H) :
    star (amp E i₀ X) = amp E i₀ (star X) := by
  simp only [amp, star_sum, star_mul, iF_star hE, mul_assoc]

theorem iF_amp_smul (i₀ : Fin E.k) (c : ℂ) (X : H →L[ℂ] H) :
    amp E i₀ (c • X) = c • amp E i₀ X := by
  simp only [amp, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]

/-- The commutant of a finite type I factor is a factor. -/
theorem iF_factor_comm (hE : E.IsFor F) {z : H →L[ℂ] H}
    (hz1 : ∀ i j, z * E.e i j = E.e i j * z)
    (hz2 : ∀ w : H →L[ℂ] H, (∀ i j, w * E.e i j = E.e i j * w) → z * w = w * z) :
    ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  have hk := hE.1
  set i₀ : Fin E.k := ⟨0, hk⟩
  obtain ⟨u, hu0, hu⟩ := iF_exists_vec hE i₀
  set e00 := E.e i₀ i₀ with he00
  have hz00 : z * e00 = e00 * z := hz1 i₀ i₀
  have key : ∀ X, z * e00 * X * e00 = e00 * X * e00 * z := by
    intro X
    have h := hz2 (amp E i₀ X) (fun i j => iF_amp_comm hE i₀ X i j)
    have h00 : e00 * amp E i₀ X * e00 = e00 * X * e00 := by
      simp only [he00, amp, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single i₀]
      · have : E.e i₀ i₀ * (E.e i₀ i₀ * X * E.e i₀ i₀) * E.e i₀ i₀ =
            (E.e i₀ i₀ * E.e i₀ i₀) * X * (E.e i₀ i₀ * E.e i₀ i₀) := by simp only [mul_assoc]
        rw [this, iF_mul hE]
        simp
      · intro b _ hb
        have : E.e i₀ i₀ * (E.e b i₀ * X * E.e i₀ b) * E.e i₀ i₀ =
            (E.e i₀ i₀ * E.e b i₀) * X * (E.e i₀ b * E.e i₀ i₀) := by simp only [mul_assoc]
        rw [this, iF_mul hE]
        simp [Ne.symm hb]
      · simp
    calc z * e00 * X * e00 = z * (e00 * amp E i₀ X * e00) := by rw [h00]; simp only [mul_assoc]
      _ = e00 * (z * amp E i₀ X) * e00 := by
        simp only [mul_assoc]; rw [← mul_assoc z e00, hz00, mul_assoc]
      _ = e00 * (amp E i₀ X * z) * e00 := by rw [h]
      _ = e00 * amp E i₀ X * e00 * z := by simp only [mul_assoc]; rw [hz00]
      _ = e00 * X * e00 * z := by rw [h00]
  have huu : (⟪u, u⟫_ℂ) ≠ 0 := by
    rw [inner_self_ne_zero]; exact hu0
  set c : ℂ := ⟪u, e00 (z u)⟫_ℂ / ⟪u, u⟫_ℂ with hc
  have hze : z * e00 = c • e00 := by
    ext ξ
    have h := congrArg (fun T : H →L[ℂ] H => T u) (key (InnerProductSpace.rankOne ℂ ξ u))
    simp only [ContinuousLinearMap.mul_apply, hu, InnerProductSpace.rankOne_apply,
      map_smul] at h
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, hc]
    rw [div_eq_mul_inv, mul_comm, mul_smul, ← h, smul_smul, inv_mul_cancel₀ huu, one_smul]
  have hkk : ∀ k, z * E.e k k = c • E.e k k := by
    intro k
    have h1 : E.e k k = E.e k i₀ * e00 * E.e i₀ k := by
      rw [he00, iF_mul hE k i₀ i₀ i₀]
      simp only [if_true]
      rw [iF_mul hE]
      simp
    rw [h1, ← mul_assoc, ← mul_assoc, hz1 k i₀, mul_assoc (E.e k i₀) z, hze]
    simp only [mul_smul_comm, smul_mul_assoc]
  refine ⟨c, ?_⟩
  calc z = z * ∑ k, E.e k k := by rw [iF_sum hE, mul_one]
    _ = ∑ k, c • E.e k k := by rw [Finset.mul_sum]; simp only [hkk]
    _ = c • 1 := by rw [← Finset.smul_sum, iF_sum hE]

/-- The commutant of a finite type I factor has a minimal projection. -/
theorem iF_exists_minproj (hE : E.IsFor F) :
    ∃ p : H →L[ℂ] H, (∀ i j, p * E.e i j = E.e i j * p) ∧ IsStarProjection p ∧ p ≠ 0 ∧
      ∀ x : H →L[ℂ] H, (∀ i j, x * E.e i j = E.e i j * x) → ∃ c : ℂ, p * x * p = c • p := by
  have hk := hE.1
  set i₀ : Fin E.k := ⟨0, hk⟩
  obtain ⟨u, hu1, hu⟩ := iF_exists_unit hE i₀
  have huu : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu1]; simp
  set R := InnerProductSpace.rankOne ℂ u u with hR
  have hRR : R * E.e i₀ i₀ * R = R := by
    ext v
    simp [hR, ContinuousLinearMap.mul_apply, InnerProductSpace.rankOne_apply, hu, huu, hu1]
  have hRs : star R = R := by
    rw [ContinuousLinearMap.star_eq_adjoint, hR, InnerProductSpace.adjoint_rankOne]
  refine ⟨amp E i₀ R, fun i j => iF_amp_comm hE i₀ R i j, ?_, ?_, ?_⟩
  · rw [isStarProjection_iff']
    refine ⟨?_, ?_⟩
    · rw [iF_amp_mul_amp hE, hRR]
    · rw [iF_star_amp hE, hRs]
  · intro h0
    have h1 : amp E i₀ R u = u := by
      simp only [amp, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [hu]
        simp [hR, InnerProductSpace.rankOne_apply, huu, hu, hu1]
      · intro b _ hb
        have : E.e i₀ b u = 0 := by
          rw [← hu, ← ContinuousLinearMap.mul_apply, iF_mul hE]
          simp [hb]
        simp [this]
      · simp
    rw [h0] at h1
    have : u = 0 := by rw [← h1]; simp
    rw [this, norm_zero] at hu1
    exact zero_ne_one hu1
  · intro x hx
    refine ⟨⟪u, x u⟫_ℂ, ?_⟩
    rw [mul_assoc, iF_mul_amp hE i₀ hx, iF_amp_mul_amp hE, ← iF_amp_smul]
    congr 1
    ext v
    have hxu : E.e i₀ i₀ (x u) = x u := by
      rw [← ContinuousLinearMap.mul_apply, ← hx, ContinuousLinearMap.mul_apply, hu]
    simp [hR, ContinuousLinearMap.mul_apply, InnerProductSpace.rankOne_apply, hxu, smul_smul,
      mul_comm]

end MU

/-! ## Matrix lemma: a nonzero projection matrix has a corner with matrix units -/

section MatrixLemma
open Matrix

theorem proj_matrix_units {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P)
    (hPs : Pᴴ = P) (hP0 : P ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (M : ι → ι → Matrix (Fin N) (Fin N) ℂ),
      (∀ a b c d, M a b * M c d = if b = c then M a d else 0) ∧
      (∀ a b, (M a b)ᴴ = M b a) ∧
      (∑ a, M a a = P) ∧
      (∀ c : Matrix (Fin N) (Fin N) ℂ, ∃ f : ι → ι → ℂ, P * c * P = ∑ a, ∑ b, f a b • M a b) ∧
      (∀ f : ι → ι → ℂ, ∑ a, ∑ b, f a b • M a b = 0 → f = 0) := by
  have hH : P.IsHermitian := hPs
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hUdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set D : Matrix (Fin N) (Fin N) ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hDdef
  have hPD : P = U * D * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hD : star U * P * U = D := by
    rw [hPD]
    calc star U * (U * D * star U) * U = (star U * U) * D * (star U * U) := by
          simp only [mul_assoc]
      _ = D := by rw [hU1, one_mul, mul_one]
  have hDD : D * D = D := by
    calc D * D = star U * P * U * (star U * P * U) := by rw [hD]
      _ = star U * (P * (U * star U) * P) * U := by simp only [mul_assoc]
      _ = D := by rw [hU2, mul_one, hPP, hD]
  have hev : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have h := congrFun (congrFun hDD i) i
    simp only [hDdef, diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply] at h
    have h2 : (hH.eigenvalues i) * (hH.eigenvalues i) = hH.eigenvalues i := by
      exact_mod_cast h
    have h3 : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left; exact h4
    · right; linarith
  let ι := {i : Fin N // hH.eigenvalues i = 1}
  let M : ι → ι → Matrix (Fin N) (Fin N) ℂ := fun a b => U * single a.1 b.1 1 * star U
  have hDsum : D = ∑ a : ι, single a.1 a.1 (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [hDdef, diagonal_apply, Function.comp_apply, single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, and_self]
      rcases hev i with h | h
      · have h0 : ∀ a : ι, ¬ (a.1 = i) := fun a ha => by
          have := a.2
          rw [ha, h] at this
          norm_num at this
        simp [h, h0]
      · rw [h]
        rw [Finset.sum_eq_single (⟨i, h⟩ : ι)]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro hb2
          exact hb (Subtype.ext hb2)
        · simp
    · rw [if_neg hij]
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hij (h1.symm.trans h2)
  have hM1 : ∀ a b c d, M a b * M c d = if b = c then M a d else 0 := by
    intro a b c d
    have : M a b * M c d = U * (single a.1 b.1 (1 : ℂ) * single c.1 d.1 1) * star U := by
      calc M a b * M c d = U * single a.1 b.1 1 * (star U * U) * single c.1 d.1 1 * star U := by
            simp only [M, mul_assoc]
        _ = _ := by rw [hU1, mul_one]; simp only [mul_assoc]
    rw [this]
    by_cases hbc : b = c
    · subst hbc
      simp [M]
    · rw [single_mul_single_of_ne (h := (show (b : Fin N) ≠ c from fun h => hbc (Subtype.ext h)))]
      simp [hbc]
  have hM2 : ∀ a b, (M a b)ᴴ = M b a := by
    intro a b
    simp only [M, conjTranspose_mul, conjTranspose_single, star_one]
    rw [show (star U)ᴴ = U from by rw [star_eq_conjTranspose, conjTranspose_conjTranspose]]
    rw [show Uᴴ = star U from rfl]
    simp only [mul_assoc]
  have hM3 : ∑ a, M a a = P := by
    simp only [M]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hDsum, ← hPD]
  refine ⟨ι, inferInstance, inferInstance, ?_, M, hM1, hM2, hM3, ?_, ?_⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    apply hP0
    rw [← hM3]
    simp
  · intro c
    refine ⟨fun a b => (star U * c * U) a.1 b.1, ?_⟩
    have hP' : P * c * P = (∑ a, M a a) * c * (∑ a, M a a) := by rw [hM3]
    rw [hP', Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [M]
    calc U * single a.1 a.1 1 * star U * c * (U * single b.1 b.1 1 * star U)
        = U * (single a.1 a.1 1 * (star U * c * U) * single b.1 b.1 (1 : ℂ)) * star U := by
          simp only [mul_assoc]
      _ = _ := by
          rw [single_mul_mul_single]
          simp only [one_mul, mul_one]
          rw [show single a.1 b.1 ((star U * c * U) a.1 b.1) =
              (star U * c * U) a.1 b.1 • single a.1 b.1 (1 : ℂ) by
            rw [smul_single, smul_eq_mul, mul_one]]
          simp only [mul_smul_comm, smul_mul_assoc]
  · intro f hf
    funext a b
    have h1 : (∑ a, ∑ b, f a b • single a.1 b.1 (1 : ℂ)) = 0 := by
      have : star U * (∑ a, ∑ b, f a b • M a b) * U = ∑ a, ∑ b, f a b • single a.1 b.1 (1 : ℂ) := by
        simp only [M, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        congr 1
        calc star U * (U * single a.1 b.1 1 * star U) * U
            = (star U * U) * single a.1 b.1 1 * (star U * U) := by simp only [mul_assoc]
          _ = _ := by rw [hU1, one_mul, mul_one]
      rw [← this, hf]
      simp
    have h2 := congrFun (congrFun h1 a.1) b.1
    rw [Matrix.sum_apply] at h2
    simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h2
    rw [Finset.sum_eq_single a] at h2
    · rw [Finset.sum_eq_single b] at h2
      · simpa using h2
      · intro b' _ hb'
        rw [if_neg]
        rintro ⟨_, h⟩
        exact hb' (Subtype.ext h)
      · simp
    · intro a' _ ha'
      apply Finset.sum_eq_zero
      intro b' _
      rw [if_neg]
      rintro ⟨h, _⟩
      exact ha' (Subtype.ext h)
    · simp



end MatrixLemma

/-! ## Families of matrix units over general index types -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum2_reindex {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M] (eqv : α ≃ ι)
    (f : ι → ι → M) : ∑ a, ∑ b, f (eqv a) (eqv b) = ∑ i, ∑ j, f i j := by
  rw [← eqv.sum_comp (fun i => ∑ j, f i j)]
  apply Finset.sum_congr rfl
  intro a _
  exact eqv.sum_comp (f (eqv a))

theorem isFTI_of_family [Nonempty ι]
    (e : ι → ι → (H →L[ℂ] H)) (F : Set (H →L[ℂ] H))
    (hli : ∀ c : ι → ι → ℂ, (∑ i, ∑ j, c i j • e i j) = 0 → c = 0)
    (hmul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (hstar : ∀ i j, star (e i j) = e j i)
    (hsum : ∑ i, e i i = 1)
    (hF : F = {x | ∃ c : ι → ι → ℂ, x = ∑ i, ∑ j, c i j • e i j}) :
    IsFiniteTypeIFactor F := by
  set eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with heqv
  refine ⟨⟨Fintype.card ι, fun a b => e (eqv a) (eqv b)⟩, Fintype.card_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have h1 := hli (fun i j => c (eqv.symm i) (eqv.symm j)) (by
      rw [← sum2_reindex eqv]
      simpa using hc)
    funext a b
    have := congrFun (congrFun h1 (eqv a)) (eqv b)
    simpa using this
  · intro i j k l
    show e (eqv i) (eqv j) * e (eqv k) (eqv l) = if j = k then e (eqv i) (eqv l) else 0
    rw [hmul]
    simp [eqv.injective.eq_iff]
  · intro i j
    exact hstar _ _
  · show ∑ i, e (eqv i) (eqv i) = 1
    rw [eqv.sum_comp (fun i => e i i)]
    exact hsum
  · rw [hF]
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun a b => c (eqv a) (eqv b), ?_⟩
      exact (sum2_reindex eqv (fun i j => c i j • e i j)).symm
    · rintro ⟨c, rfl⟩
      refine ⟨fun i j => c (eqv.symm i) (eqv.symm j), ?_⟩
      rw [← sum2_reindex eqv]
      simp

/-- The star subalgebra spanned by a family of matrix units. -/
noncomputable def muAlg (e : ι → ι → (H →L[ℂ] H))
    (hmul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (hstar : ∀ i j, star (e i j) = e j i) (hsum : ∑ i, e i i = 1) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.range (muMap e)
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, (muMap_mul e hmul c d).symm⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, muMap_add e c d⟩
  algebraMap_mem' := by
    intro r
    refine ⟨r • 1, ?_⟩
    rw [muMap_smul, muMap_one e hsum, Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨star c, (muMap_star e hstar c).symm⟩

theorem muMap_single (e : ι → ι → (H →L[ℂ] H)) (a b : ι) :
    muMap e (fun i j => if i = a ∧ j = b then 1 else 0) = e a b := by
  unfold muMap
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi; simp [hi]
  · simp

omit [DecidableEq ι] in
theorem muMap_zero (e : ι → ι → (H →L[ℂ] H)) : muMap e 0 = 0 := by
  simp [muMap]

omit [DecidableEq ι] in
theorem muMap_sub (e : ι → ι → (H →L[ℂ] H)) (c d : Matrix ι ι ℂ) :
    muMap e (c - d) = muMap e c - muMap e d := by
  simp only [muMap, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem muMap_sum {α : Type*} (e : ι → ι → (H →L[ℂ] H)) (s : Finset α)
    (c : α → Matrix ι ι ℂ) : muMap e (∑ a ∈ s, c a) = ∑ a ∈ s, muMap e (c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [muMap_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, muMap_add, ih]

end Family

section MU2

variable {F : Set (H →L[ℂ] H)} {E : MatrixUnits H}

theorem amp_sum {α : Type*} (E : MatrixUnits H) (i₀ : Fin E.k) (s : Finset α)
    (X : α → H →L[ℂ] H) : amp E i₀ (∑ a ∈ s, X a) = ∑ a ∈ s, amp E i₀ (X a) := by
  unfold amp
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem amp_zero (E : MatrixUnits H) (i₀ : Fin E.k) : amp E i₀ 0 = 0 := by
  simp [amp]

theorem iF_e00_amp_e00 (hE : E.IsFor F) (i₀ : Fin E.k) (X : H →L[ℂ] H) :
    E.e i₀ i₀ * amp E i₀ X * E.e i₀ i₀ = E.e i₀ i₀ * X * E.e i₀ i₀ := by
  simp only [amp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i₀]
  · have : E.e i₀ i₀ * (E.e i₀ i₀ * X * E.e i₀ i₀) * E.e i₀ i₀ =
        (E.e i₀ i₀ * E.e i₀ i₀) * X * (E.e i₀ i₀ * E.e i₀ i₀) := by simp only [mul_assoc]
    rw [this, iF_mul hE]
    simp
  · intro b _ hb
    have : E.e i₀ i₀ * (E.e b i₀ * X * E.e i₀ b) * E.e i₀ i₀ =
        (E.e i₀ i₀ * E.e b i₀) * X * (E.e i₀ b * E.e i₀ i₀) := by simp only [mul_assoc]
    rw [this, iF_mul hE]
    simp [Ne.symm hb]
  · simp

theorem iF_amp_corner (hE : E.IsFor F) (i₀ : Fin E.k) {x : H →L[ℂ] H}
    (hx : ∀ i j, x * E.e i j = E.e i j * x) :
    amp E i₀ (E.e i₀ i₀ * x * E.e i₀ i₀) = x := by
  unfold amp
  have h1 : ∀ k, E.e k i₀ * (E.e i₀ i₀ * x * E.e i₀ i₀) * E.e i₀ k = x * E.e k k := by
    intro k
    calc E.e k i₀ * (E.e i₀ i₀ * x * E.e i₀ i₀) * E.e i₀ k
        = (E.e k i₀ * E.e i₀ i₀) * x * (E.e i₀ i₀ * E.e i₀ k) := by simp only [mul_assoc]
      _ = E.e k i₀ * x * E.e i₀ k := by rw [iF_mul hE, iF_mul hE]; simp
      _ = x * (E.e k i₀ * E.e i₀ k) := by rw [← hx]; simp only [mul_assoc]
      _ = x * E.e k k := by rw [iF_mul hE]; simp
  simp only [h1]
  rw [← Finset.mul_sum, iF_sum hE, mul_one]

theorem iF_coef_sum (hE : E.IsFor F) (Y : Fin E.k → Fin E.k → (H →L[ℂ] H))
    (hY : ∀ i j p q, Y i j * E.e p q = E.e p q * Y i j) (i₁ j₁ : Fin E.k) :
    coef E (∑ i, ∑ j, E.e i j * Y i j) i₁ j₁ = Y i₁ j₁ := by
  unfold coef
  have h1 : ∀ k, E.e k i₁ * (∑ i, ∑ j, E.e i j * Y i j) * E.e j₁ k = E.e k k * Y i₁ j₁ := by
    intro k
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single j₁]
      · calc E.e k i₁ * (E.e i₁ j₁ * Y i₁ j₁) * E.e j₁ k
            = (E.e k i₁ * E.e i₁ j₁) * (Y i₁ j₁ * E.e j₁ k) := by simp only [mul_assoc]
          _ = E.e k j₁ * (E.e j₁ k * Y i₁ j₁) := by rw [iF_mul hE, hY]; simp
          _ = E.e k k * Y i₁ j₁ := by rw [← mul_assoc, iF_mul hE]; simp
      · intro j _ hj
        calc E.e k i₁ * (E.e i₁ j * Y i₁ j) * E.e j₁ k
            = (E.e k i₁ * E.e i₁ j) * (Y i₁ j * E.e j₁ k) := by simp only [mul_assoc]
          _ = E.e k j * (E.e j₁ k * Y i₁ j) := by rw [iF_mul hE, hY]; simp
          _ = 0 := by rw [← mul_assoc, iF_mul hE]; simp [hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      calc E.e k i₁ * (E.e i j * Y i j) * E.e j₁ k
          = (E.e k i₁ * E.e i j) * Y i j * E.e j₁ k := by simp only [mul_assoc]
        _ = 0 := by rw [iF_mul hE]; simp [Ne.symm hi]
    · simp
  simp only [h1]
  rw [← Finset.sum_mul, iF_sum hE, one_mul]

end MU2

/-! ## Tensor product of two commuting finite type I factors -/

theorem tensor_props {S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)} {E G : MatrixUnits H}
    (hE : E.IsFor (S₁ : Set (H →L[ℂ] H))) (hG : G.IsFor (S₂ : Set (H →L[ℂ] H)))
    (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, x * y = y * x) :
    IsFiniteTypeIFactor ((S₁ ⊔ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) ∧
    ∀ z : H →L[ℂ] H, (∀ x ∈ S₁, z * x = x * z) → (∀ y ∈ S₂, z * y = y * z) →
      ∀ w ∈ S₁ ⊔ S₂, z * w = w * z := by
  classical
  set T : (Fin E.k × Fin G.k) → (Fin E.k × Fin G.k) → (H →L[ℂ] H) :=
    fun a b => E.e a.1 b.1 * G.e a.2 b.2 with hT
  have hEG : ∀ i j p q, E.e i j * G.e p q = G.e p q * E.e i j := fun i j p q =>
    hcomm _ (iF_mem hE i j) _ (iF_mem hG p q)
  have hTmul : ∀ a b c d, T a b * T c d = if b = c then T a d else 0 := by
    intro a b c d
    simp only [hT]
    calc E.e a.1 b.1 * G.e a.2 b.2 * (E.e c.1 d.1 * G.e c.2 d.2)
        = E.e a.1 b.1 * (G.e a.2 b.2 * E.e c.1 d.1) * G.e c.2 d.2 := by simp only [mul_assoc]
      _ = (E.e a.1 b.1 * E.e c.1 d.1) * (G.e a.2 b.2 * G.e c.2 d.2) := by
          rw [← hEG]; simp only [mul_assoc]
      _ = _ := by
          rw [iF_mul hE, iF_mul hG]
          by_cases h1 : b.1 = c.1 <;> by_cases h2 : b.2 = c.2 <;> simp [h1, h2, Prod.ext_iff]
  have hTstar : ∀ a b, star (T a b) = T b a := by
    intro a b
    simp only [hT, star_mul, iF_star hE, iF_star hG]
    exact (hEG _ _ _ _).symm
  have hTsum : ∑ a, T a a = 1 := by
    simp only [hT]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, iF_sum hG, mul_one, iF_sum hE]
  have hTli : ∀ c : (Fin E.k × Fin G.k) → (Fin E.k × Fin G.k) → ℂ,
      (∑ a, ∑ b, c a b • T a b) = 0 → c = 0 := by
    intro c hc
    set Y : Fin E.k → Fin E.k → (H →L[ℂ] H) :=
      fun i j => ∑ p, ∑ q, c (i, p) (j, q) • G.e p q with hY
    have hYc : ∀ i j p q, Y i j * E.e p q = E.e p q * Y i j := by
      intro i j p q
      simp only [hY, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hEG]
    have hsumY : (∑ a, ∑ b, c a b • T a b) = ∑ i, ∑ j, E.e i j * Y i j := by
      simp only [hT, hY, Fintype.sum_prod_type, Finset.mul_sum, mul_smul_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    have h0 : ∀ i j, Y i j = 0 := by
      intro i j
      have := iF_coef_sum hE Y hYc i j
      rw [← hsumY, hc] at this
      rw [← this]
      simp [coef]
    funext a b
    have h1 := iF_li hG (fun p q => c (a.1, p) (b.1, q)) (h0 a.1 b.1)
    have := congrFun (congrFun h1 a.2) b.2
    simpa using this
  set S := muAlg T hTmul hTstar hTsum with hS
  have hTmemS : ∀ a b, T a b ∈ S := fun a b => ⟨_, muMap_single T a b⟩
  have hEmemS : ∀ i j, E.e i j ∈ S := by
    intro i j
    have : E.e i j = ∑ p, T (i, p) (j, p) := by
      simp only [hT, ← Finset.mul_sum, iF_sum hG, mul_one]
    rw [this]
    exact sum_mem (fun p _ => hTmemS _ _)
  have hGmemS : ∀ p q, G.e p q ∈ S := by
    intro p q
    have : G.e p q = ∑ i, T (i, p) (i, q) := by
      simp only [hT, ← Finset.sum_mul, iF_sum hE, one_mul]
    rw [this]
    exact sum_mem (fun i _ => hTmemS _ _)
  have hS1 : S₁ ≤ S := by
    intro x hx
    have hx' : x ∈ (S₁ : Set (H →L[ℂ] H)) := hx
    rw [iF_eq hE] at hx'
    obtain ⟨c, rfl⟩ := hx'
    exact sum_mem (fun i _ => sum_mem (fun j _ => SMulMemClass.smul_mem _ (hEmemS i j)))
  have hS2 : S₂ ≤ S := by
    intro x hx
    have hx' : x ∈ (S₂ : Set (H →L[ℂ] H)) := hx
    rw [iF_eq hG] at hx'
    obtain ⟨c, rfl⟩ := hx'
    exact sum_mem (fun i _ => sum_mem (fun j _ => SMulMemClass.smul_mem _ (hGmemS i j)))
  have hset : ((S₁ ⊔ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
      {x | ∃ c : (Fin E.k × Fin G.k) → (Fin E.k × Fin G.k) → ℂ, x = ∑ a, ∑ b, c a b • T a b} := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := (sup_le hS1 hS2) hx
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      apply sum_mem
      intro a _
      apply sum_mem
      intro b _
      apply SMulMemClass.smul_mem
      exact mul_mem (le_sup_left (a := S₁) (b := S₂) (iF_mem hE _ _))
        (le_sup_right (a := S₁) (b := S₂) (iF_mem hG _ _))
  have : Nonempty (Fin E.k × Fin G.k) := ⟨(⟨0, hE.1⟩, ⟨0, hG.1⟩)⟩
  refine ⟨isFTI_of_family T _ hTli hTmul hTstar hTsum hset, ?_⟩
  intro z hz1 hz2 w hw
  have hzT : ∀ a b, z * T a b = T a b * z := by
    intro a b
    simp only [hT]
    rw [← mul_assoc, hz1 _ (iF_mem hE _ _), mul_assoc, hz2 _ (iF_mem hG _ _), mul_assoc]
  have hw' : w ∈ ((S₁ ⊔ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) := hw
  rw [hset] at hw'
  obtain ⟨c, rfl⟩ := hw'
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hzT]

/-! ## Relative commutant of a unital inclusion of finite type I factors -/

theorem relcomm_FTI {S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)} (hle : S₁ ≤ S₂)
    {E G : MatrixUnits H} (hE : E.IsFor (S₁ : Set (H →L[ℂ] H)))
    (hG : G.IsFor (S₂ : Set (H →L[ℂ] H))) :
    IsFiniteTypeIFactor ((StarSubalgebra.centralizer ℂ (S₁ : Set (H →L[ℂ] H)) ⊓ S₂ :
      StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) := by
  classical
  have hk := hE.1
  set i₀ : Fin E.k := ⟨0, hk⟩ with hi₀
  set e00 := E.e i₀ i₀ with he00
  set Φ := muMap G.e with hΦ
  have hΦmul : ∀ c d, Φ c * Φ d = Φ (c * d) := muMap_mul G.e (iF_mul hG)
  have hΦstar : ∀ c, star (Φ c) = Φ (star c) := muMap_star G.e (iF_star hG)
  have hΦ0 : Φ 0 = 0 := muMap_zero G.e
  have hΦinj : ∀ c d, Φ c = Φ d → c = d := by
    intro c d h
    have h1 : Φ (c - d) = 0 := by
      simp only [hΦ] at h ⊢
      rw [muMap_sub, h, sub_self]
    exact sub_eq_zero.mp (iF_li hG (c - d) h1)
  have hmemS2 : ∀ x, x ∈ S₂ ↔ ∃ c, x = Φ c := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ (S₂ : Set (H →L[ℂ] H)) := hx
      rw [iF_eq hG] at hx'
      exact hx'
    · rintro ⟨c, rfl⟩
      have : Φ c ∈ (S₂ : Set (H →L[ℂ] H)) := by
        rw [iF_eq hG]
        exact ⟨c, rfl⟩
      exact this
  obtain ⟨P, hP⟩ := (hmemS2 e00).mp (hle (iF_mem hE i₀ i₀))
  have hPP : P * P = P := by
    apply hΦinj
    rw [← hΦmul, ← hP, he00, iF_mul hE]
    simp
  have hPs : P.conjTranspose = P := by
    apply hΦinj
    rw [← Matrix.star_eq_conjTranspose, ← hΦstar, ← hP, he00, iF_star hE]
  have hP0 : P ≠ 0 := by
    intro h
    apply iF_ne_zero hE i₀
    rw [← he00, hP, h, hΦ0]
  obtain ⟨ι, _, _, _, M, hM1, hM2, hM3, hM4, hM5⟩ := proj_matrix_units P hPP hPs hP0
  set h : ι → ι → (H →L[ℂ] H) := fun a b => Φ (M a b) with hh
  have hhmul : ∀ a b c d, h a b * h c d = if b = c then h a d else 0 := by
    intro a b c d
    simp only [hh, hΦmul, hM1]
    split_ifs
    · rfl
    · exact hΦ0
  have hhstar : ∀ a b, star (h a b) = h b a := by
    intro a b
    simp only [hh, hΦstar, Matrix.star_eq_conjTranspose, hM2]
  have hhsum : ∑ a, h a a = e00 := by
    simp only [hh]
    rw [hΦ, ← muMap_sum, hM3, hP, hΦ]
  have hMP : ∀ a b, M a b * P = M a b := by
    intro a b
    rw [← hM3, Finset.mul_sum]
    simp only [hM1]
    rw [Finset.sum_ite_eq]
    simp
  have hPM : ∀ a b, P * M a b = M a b := by
    intro a b
    rw [← hM3, Finset.sum_mul]
    simp only [hM1]
    rw [Finset.sum_ite_eq']
    simp
  have hhe : ∀ a b, h a b * e00 = h a b := by
    intro a b
    rw [hP]
    simp only [hh, hΦmul, hMP]
  have hcorner : ∀ y ∈ S₂, ∃ f : ι → ι → ℂ, e00 * y * e00 = ∑ a, ∑ b, f a b • h a b := by
    intro y hy
    obtain ⟨c, rfl⟩ := (hmemS2 y).mp hy
    obtain ⟨f, hf⟩ := hM4 c
    refine ⟨f, ?_⟩
    rw [hP, hΦmul, hΦmul, hf]
    simp only [hh, hΦ, muMap_sum, muMap_smul]
  have hhcorner : ∀ a b, e00 * h a b * e00 = h a b := by
    intro a b
    rw [mul_assoc, hhe, hP]
    simp only [hh, hΦmul, hPM]
  have hhli : ∀ f : ι → ι → ℂ, ∑ a, ∑ b, f a b • h a b = 0 → f = 0 := by
    intro f hf
    apply hM5
    apply hΦinj
    rw [hΦ0]
    simp only [hΦ, muMap_sum, muMap_smul]
    exact hf
  set E' : ι → ι → (H →L[ℂ] H) := fun a b => amp E i₀ (h a b) with hE'
  have hE'comm : ∀ a b i j, E' a b * E.e i j = E.e i j * E' a b := by
    intro a b i j
    exact iF_amp_comm hE i₀ _ i j
  apply isFTI_of_family E' _
  · intro f hf
    apply hhli
    have := congrArg (fun x => e00 * x * e00) hf
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_zero,
      zero_mul] at this
    simp only [hE', he00, iF_e00_amp_e00 hE] at this
    simp only [← he00, hhcorner] at this
    exact this
  · intro a b c d
    simp only [hE', iF_amp_mul_amp hE, ← he00, hhe, hhmul]
    split_ifs
    · rfl
    · exact amp_zero E i₀
  · intro a b
    simp only [hE', iF_star_amp hE, hhstar]
  · simp only [hE']
    rw [← amp_sum, hhsum]
    have := iF_amp_corner hE i₀ (x := 1) (fun i j => by simp)
    simpa [he00, iF_mul hE] using this
  · ext x
    simp only [SetLike.mem_coe, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxe : ∀ i j, x * E.e i j = E.e i j * x := fun i j =>
        ((hx1 _ (iF_mem hE i j)).1).symm
      obtain ⟨f, hf⟩ := hcorner x hx2
      refine ⟨f, ?_⟩
      rw [← iF_amp_corner hE i₀ hxe, ← he00, hf, amp_sum]
      simp only [amp_sum, iF_amp_smul, hE']
    · rintro ⟨f, rfl⟩
      have hzc : ∀ i j, (∑ a, ∑ b, f a b • E' a b) * E.e i j =
          E.e i j * (∑ a, ∑ b, f a b • E' a b) := by
        intro i j
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hE'comm]
      have hcomm := iF_comm_of_comm_e hE hzc
      constructor
      · intro g hg
        exact ⟨(hcomm g hg).symm, (hcomm (star g) (star_mem (s := S₁) hg)).symm⟩
      · apply sum_mem
        intro a _
        apply sum_mem
        intro b _
        apply SMulMemClass.smul_mem
        simp only [hE', amp]
        apply sum_mem
        intro k _
        exact mul_mem (mul_mem (hle (iF_mem hE _ _)) ((hmemS2 _).mpr ⟨_, rfl⟩))
          (hle (iF_mem hE _ _))

theorem mem_commutantOf_iff (s : Set (H →L[ℂ] H)) (y : H →L[ℂ] H) :
    y ∈ (commutantOf s : Set (H →L[ℂ] H)) ↔
      ∀ g ∈ s, g * y = y * g ∧ star g * y = y * star g :=
  StarSubalgebra.mem_centralizer_iff ℂ

end P2M_ac38728e

open P2M_ac38728e in
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hAB : IsHaagSetting A B) (m n : ℕ) (hmn : m ≤ n) :
    IsFiniteTypeIFactor (Amn A m n) ∧ IsFiniteTypeIFactor (Amn B m n) ∧
      IsFiniteTypeIFactor (Dn A B m) ∧ IsTypeIFactor (Cn A B n) ∧
      (∀ x ∈ Amn A m n, ∀ y ∈ Amn B m n, x * y = y * x) ∧
      (∀ x ∈ Amn A m n, ∀ y ∈ Cn A B n, x * y = y * x) ∧
      (∀ x ∈ Amn A m n, ∀ y ∈ Dn A B m, x * y = y * x) ∧
      (∀ x ∈ Amn B m n, ∀ y ∈ Cn A B n, x * y = y * x) ∧
      (∀ x ∈ Amn B m n, ∀ y ∈ Dn A B m, x * y = y * x) ∧
      (∀ x ∈ Cn A B n, ∀ y ∈ Dn A B m, x * y = y * x) ∧
      GeneratesAll (Amn A m n ∪ Amn B m n ∪ Cn A B n ∪ Dn A B m) := by
  classical
  obtain ⟨EAm, hEAm⟩ := hAB.finA m
  obtain ⟨EAn, hEAn⟩ := hAB.finA n
  obtain ⟨EBm, hEBm⟩ := hAB.finB m
  obtain ⟨EBn, hEBn⟩ := hAB.finB n
  have hAmn : A m ≤ A n := hAB.monoA hmn
  have hBmn : B m ≤ B n := hAB.monoB hmn
  obtain ⟨hDm, hcommDm⟩ := tensor_props hEAm hEBm (fun x hx y hy => hAB.commute m m x hx y hy)
  obtain ⟨hDn, hcommDn⟩ := tensor_props hEAn hEBn (fun x hx y hy => hAB.commute n n x hx y hy)
  obtain ⟨ED, hED⟩ := hDn
  have hDmn : A m ⊔ B m ≤ A n ⊔ B n := sup_le_sup hAmn hBmn
  have memAmnA : ∀ x, x ∈ Amn A m n ↔
      (∀ g ∈ A m, g * x = x * g ∧ star g * x = x * star g) ∧ x ∈ A n := by
    intro x
    show x ∈ (StarSubalgebra.centralizer ℂ (A m : Set (H →L[ℂ] H)) ⊓ A n) ↔ _
    rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
    rfl
  have memAmnB : ∀ x, x ∈ Amn B m n ↔
      (∀ g ∈ B m, g * x = x * g ∧ star g * x = x * star g) ∧ x ∈ B n := by
    intro x
    show x ∈ (StarSubalgebra.centralizer ℂ (B m : Set (H →L[ℂ] H)) ⊓ B n) ↔ _
    rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
    rfl
  have memCn : ∀ y, y ∈ Cn A B n ↔
      ∀ g ∈ Dn A B n, g * y = y * g ∧ star g * y = y * star g :=
    fun y => mem_commutantOf_iff _ y
  have memDn : ∀ k y, y ∈ Dn A B k ↔ y ∈ A k ⊔ B k := fun _ _ => Iff.rfl
  -- elements commuting with all matrix units of `D_n` lie in `C_n`
  have toCn : ∀ w : H →L[ℂ] H, (∀ i j, w * ED.e i j = ED.e i j * w) → w ∈ Cn A B n := by
    intro w hw
    rw [memCn]
    intro g hg
    have hc := iF_comm_of_comm_e hED hw
    have hg' : star g ∈ Dn A B n := by
      rw [memDn] at hg ⊢
      exact star_mem hg
    exact ⟨(hc g hg).symm, (hc (star g) hg').symm⟩
  have fromCn : ∀ y ∈ Cn A B n, ∀ i j, y * ED.e i j = ED.e i j * y := by
    intro y hy i j
    exact ((memCn y).mp hy _ (iF_mem hED i j)).1.symm
  refine ⟨relcomm_FTI hAmn hEAm hEAn, relcomm_FTI hBmn hEBm hEBn, hDm, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- `C_n` is a type I factor
    refine ⟨?_, ?_⟩
    · intro z hz hz2
      exact iF_factor_comm hED (fromCn z hz) (fun w hw => hz2 w (toCn w hw))
    · obtain ⟨p, hp1, hp2, hp3, hp4⟩ := iF_exists_minproj hED
      exact ⟨p, toCn p hp1, hp2, hp3, fun x hx => hp4 x (fromCn x hx)⟩
  · intro x hx y hy
    exact hAB.commute n n x ((memAmnA x).mp hx).2 y ((memAmnB y).mp hy).2
  · intro x hx y hy
    have hxD : x ∈ Dn A B n := (memDn n x).mpr (le_sup_left (a := A n) ((memAmnA x).mp hx).2)
    exact ((memCn y).mp hy x hxD).1
  · intro x hx y hy
    exact hcommDm x (fun g hg => (((memAmnA x).mp hx).1 g hg).1.symm)
      (fun b hb => hAB.commute n m x ((memAmnA x).mp hx).2 b hb) y ((memDn m y).mp hy)
  · intro x hx y hy
    have hxD : x ∈ Dn A B n := (memDn n x).mpr (le_sup_right (a := A n) ((memAmnB x).mp hx).2)
    exact ((memCn y).mp hy x hxD).1
  · intro x hx y hy
    exact hcommDm x (fun a ha => (hAB.commute m n a ha x ((memAmnB x).mp hx).2).symm)
      (fun g hg => (((memAmnB x).mp hx).1 g hg).1.symm) y ((memDn m y).mp hy)
  · intro x hx y hy
    exact (((memCn x).mp hx) y ((memDn n y).mpr (hDmn ((memDn m y).mp hy)))).1.symm
  · -- generation
    intro z hz
    have hzDm : ∀ y ∈ A m ⊔ B m, z * y = y * z := fun y hy =>
      hz y (Or.inr ((memDn m y).mpr hy))
    have hzAmnA : ∀ y ∈ Amn A m n, z * y = y * z := fun y hy =>
      hz y (Or.inl (Or.inl (Or.inl hy)))
    have hzAmnB : ∀ y ∈ Amn B m n, z * y = y * z := fun y hy =>
      hz y (Or.inl (Or.inl (Or.inr hy)))
    have hzCn : ∀ y ∈ Cn A B n, z * y = y * z := fun y hy =>
      hz y (Or.inl (Or.inr hy))
    -- `z` commutes with `A n`
    have hzAn : ∀ y ∈ A n, z * y = y * z := by
      intro y hy
      have hcoef : ∀ i j, coef EAm y i j ∈ Amn A m n := by
        intro i j
        rw [memAmnA]
        have hcc := iF_comm_of_comm_e hEAm (fun p q => (iF_coef_comm hEAm y i j p q).symm)
        refine ⟨fun g hg => ⟨(hcc g hg).symm, (hcc (star g) (star_mem (s := A m) hg)).symm⟩, ?_⟩
        unfold coef
        exact sum_mem (fun k _ => mul_mem (mul_mem (hAmn (iF_mem hEAm _ _)) hy)
          (hAmn (iF_mem hEAm _ _)))
      rw [iF_decomp hEAm y]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, hzDm _ (le_sup_left (a := A m) (iF_mem hEAm i j)), mul_assoc,
        hzAmnA _ (hcoef i j), mul_assoc]
    have hzBn : ∀ y ∈ B n, z * y = y * z := by
      intro y hy
      have hcoef : ∀ i j, coef EBm y i j ∈ Amn B m n := by
        intro i j
        rw [memAmnB]
        have hcc := iF_comm_of_comm_e hEBm (fun p q => (iF_coef_comm hEBm y i j p q).symm)
        refine ⟨fun g hg => ⟨(hcc g hg).symm, (hcc (star g) (star_mem (s := B m) hg)).symm⟩, ?_⟩
        unfold coef
        exact sum_mem (fun k _ => mul_mem (mul_mem (hBmn (iF_mem hEBm _ _)) hy)
          (hBmn (iF_mem hEBm _ _)))
      rw [iF_decomp hEBm y]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, hzDm _ (le_sup_right (a := A m) (iF_mem hEBm i j)), mul_assoc,
        hzAmnB _ (hcoef i j), mul_assoc]
    have hzDn : ∀ y ∈ A n ⊔ B n, z * y = y * z := hcommDn z hzAn hzBn
    exact iF_factor_comm hED (fun i j => hzDn _ ((memDn n _).mp (iF_mem hED i j)))
      (fun w hw => hzCn w (toCn w hw))
