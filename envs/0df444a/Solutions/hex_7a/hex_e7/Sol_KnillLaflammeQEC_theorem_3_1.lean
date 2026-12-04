-- Prove2me | solution 1 for KnillLaflammeQEC.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @utkuokur
-- created : 2026-12-04T18:47:36.870481+00:00
-- url     : https://prove2.me/submissions/7a22b2d3-ec42-42f3-8c2d-9dd0586f65b9

import Definitions.hex_02.hex_85.Def_KnillLaflammeQEC_correctableSet
import Definitions.hex_68.hex_26.Def_KnillLaflammeQEC_IsCorrecting

set_option autoImplicit false

open QAlgorithms

namespace KnillLaflammeQEC.Aux31

variable {ι : Type*} [Fintype ι]

theorem act_add (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x + y) = act M x + act M y := by
  simp [act, Matrix.mulVec_add]

theorem act_smul (M : Matrix ι ι ℂ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    act M (c • x) = c • act M x := by
  simp [act, Matrix.mulVec_smul]

theorem add_act (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M + N) x = act M x + act N x := by
  simp [act, Matrix.add_mulVec]

theorem smul_act (c : ℂ) (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (c • M) x = c • act M x := by
  simp [act, Matrix.smul_mulVec]

theorem zero_act (x : EuclideanSpace ℂ ι) : act (0 : Matrix ι ι ℂ) x = 0 := by
  simp [act]

/-- The action of a matrix as a linear map. -/
noncomputable def actL (M : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun := act M
  map_add' := act_add M
  map_smul' := act_smul M

theorem actL_apply (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : actL M x = act M x := rfl

/-- A linear map that sends every vector of a subspace to a multiple of itself is a scalar on
that subspace. -/
theorem scalar_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (C : Submodule ℂ V)
    (T : V →ₗ[ℂ] V) (h : ∀ ψ ∈ C, ∃ l : ℂ, T ψ = l • ψ) :
    ∃ l : ℂ, ∀ ψ ∈ C, T ψ = l • ψ := by
  by_cases hC : ∀ ψ ∈ C, ψ = 0
  · exact ⟨0, fun ψ hψ => by rw [hC ψ hψ]; simp⟩
  · push Not at hC
    obtain ⟨ψ₀, hψ₀, hne⟩ := hC
    obtain ⟨l, hl⟩ := h ψ₀ hψ₀
    refine ⟨l, fun ψ hψ => ?_⟩
    obtain ⟨m, hm⟩ := h ψ hψ
    obtain ⟨k, hk⟩ := h (ψ + ψ₀) (C.add_mem hψ hψ₀)
    rw [map_add, hm, hl, smul_add] at hk
    have h1 : (m - k) • ψ = (k - l) • ψ₀ := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, hk, add_comm]
    by_cases hmk : m = k
    · subst hmk
      have h2 : (m - l) • ψ₀ = 0 := by rw [← h1]; simp
      rcases smul_eq_zero.mp h2 with h0 | h0
      · rw [hm, sub_eq_zero.mp h0]
      · exact absurd h0 hne
    · have hψeq : ψ = ((m - k)⁻¹ * (k - l)) • ψ₀ := by
        rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hmk), one_smul]
      rw [hψeq, map_smul, hl, smul_smul, smul_smul, mul_comm]

/-- The code error vanishes if and only if every `R_r A₀` is a scalar on the code. -/
theorem codeError_eq_zero_iff {K : Type*} [Fintype K]
    (C : Submodule ℂ (EuclideanSpace ℂ ι)) (R : K → Matrix ι ι ℂ) (A₀ : Matrix ι ι ℂ) :
    codeError C R A₀ = 0 ↔ ∀ r, ∃ l : ℂ, ∀ ψ ∈ C, act (R r * A₀) ψ = l • ψ := by
  set f : EuclideanSpace ℂ ι → ℝ := fun ψ => ∑ r, ‖act (R r * A₀) ψ -
      (inner ℂ ψ (act (R r * A₀) ψ)) • ψ‖ ^ 2 with hf
  have hnn : ∀ ψ, 0 ≤ f ψ := fun ψ => Finset.sum_nonneg fun r _ => by positivity
  have hdef : codeError C R A₀ = sSup (f '' {ψ | ψ ∈ C ∧ ‖ψ‖ = 1}) := rfl
  rw [hdef]
  constructor
  · intro h0 r
    -- the image is bounded above, by compactness of the unit sphere
    have hc : ∀ r, Continuous (fun ψ => act (R r * A₀) ψ) := fun r =>
      (actL (R r * A₀)).continuous_of_finiteDimensional
    have hcont : Continuous f := by
      refine continuous_finsetSum _ fun r _ => ?_
      have h1 : Continuous fun ψ : EuclideanSpace ℂ ι => inner ℂ ψ (act (R r * A₀) ψ) :=
        continuous_id.inner (hc r)
      have h2 : Continuous fun ψ : EuclideanSpace ℂ ι =>
          (inner ℂ ψ (act (R r * A₀) ψ)) • ψ := h1.smul continuous_id
      have h3 := ((hc r).sub h2).norm
      exact h3.pow 2
    have hbdd : BddAbove (f '' {ψ | ψ ∈ C ∧ ‖ψ‖ = 1}) :=
      ((isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).bddAbove_image hcont.continuousOn).mono
        (Set.image_mono fun ψ hψ => by simpa using hψ.2)
    -- every unit vector of the code is an eigenvector
    have hunit : ∀ ψ ∈ C, ‖ψ‖ = 1 →
        act (R r * A₀) ψ = (inner ℂ ψ (act (R r * A₀) ψ)) • ψ := by
      intro ψ hψ h1
      have hle : f ψ ≤ 0 := h0 ▸ le_csSup hbdd (Set.mem_image_of_mem f ⟨hψ, h1⟩)
      have hz : f ψ = 0 := le_antisymm hle (hnn ψ)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => by positivity)).mp hz r
        (Finset.mem_univ r)
      have hnorm : ‖act (R r * A₀) ψ - (inner ℂ ψ (act (R r * A₀) ψ)) • ψ‖ = 0 := by
        simpa using hterm
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    -- hence every vector of the code is an eigenvector
    have hall : ∀ ψ ∈ C, ∃ l : ℂ, actL (R r * A₀) ψ = l • ψ := by
      intro ψ hψ
      by_cases hψ0 : ψ = 0
      · exact ⟨0, by rw [hψ0]; simp⟩
      · have hn : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hψ0
        set φ : EuclideanSpace ℂ ι := ((‖ψ‖ : ℂ)⁻¹) • ψ with hφ
        have hφC : φ ∈ C := C.smul_mem _ hψ
        have hφ1 : ‖φ‖ = 1 := by
          rw [hφ, norm_smul, norm_inv, Complex.norm_real, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ0)]
        have hψφ : ψ = (‖ψ‖ : ℂ) • φ := by
          rw [hφ, smul_smul, mul_inv_cancel₀ hn, one_smul]
        obtain ⟨l, hl⟩ : ∃ l : ℂ, act (R r * A₀) φ = l • φ := ⟨_, hunit φ hφC hφ1⟩
        refine ⟨l, ?_⟩
        rw [actL_apply]
        conv_lhs => rw [hψφ]
        rw [act_smul, hl, smul_smul, mul_comm, ← smul_smul, ← hψφ]
    exact scalar_of_eigen C (actL (R r * A₀)) hall
  · intro h
    have hz : ∀ x ∈ f '' {ψ | ψ ∈ C ∧ ‖ψ‖ = 1}, x = 0 := by
      rintro x ⟨ψ, ⟨hψ, h1⟩, rfl⟩
      refine Finset.sum_eq_zero fun r _ => ?_
      obtain ⟨l, hl⟩ := h r
      have hin : inner ℂ ψ ψ = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, h1]; simp
      rw [hl ψ hψ, inner_smul_right, hin, mul_one, sub_self, norm_zero]
      simp
    exact le_antisymm (Real.sSup_le (fun x hx => (hz x hx).le) le_rfl)
      (Real.sSup_nonneg fun x hx => (hz x hx).ge)

end KnillLaflammeQEC.Aux31

open KnillLaflammeQEC KnillLaflammeQEC.Aux31 in
theorem solution {ι K : Type*} [Fintype ι] [Fintype K]
    (C : Submodule ℂ (EuclideanSpace ℂ ι)) (R : K → Matrix ι ι ℂ) :
    (∀ A₀ : Matrix ι ι ℂ, A₀ ∈ correctableSet C R ↔
        ∀ r, ∃ l : ℂ, ∀ ψ ∈ C, QAlgorithms.act (R r * A₀) ψ = l • ψ) ∧
      (∃ S : Submodule ℂ (Matrix ι ι ℂ), (S : Set (Matrix ι ι ℂ)) = correctableSet C R) ∧
      IsCorrecting C R (fun A₀ : correctableSet C R => (A₀ : Matrix ι ι ℂ)) := by
  have key : ∀ A₀ : Matrix ι ι ℂ, A₀ ∈ correctableSet C R ↔
      ∀ r, ∃ l : ℂ, ∀ ψ ∈ C, QAlgorithms.act (R r * A₀) ψ = l • ψ :=
    fun A₀ => codeError_eq_zero_iff C R A₀
  have hadd : ∀ {A B : Matrix ι ι ℂ}, A ∈ correctableSet C R → B ∈ correctableSet C R →
      A + B ∈ correctableSet C R := by
    intro A B hA hB
    rw [key] at hA hB ⊢
    intro r
    obtain ⟨l, hl⟩ := hA r
    obtain ⟨m, hm⟩ := hB r
    exact ⟨l + m, fun ψ hψ => by rw [Matrix.mul_add, add_act, hl ψ hψ, hm ψ hψ, add_smul]⟩
  have hzero : (0 : Matrix ι ι ℂ) ∈ correctableSet C R := by
    rw [key]
    exact fun r => ⟨0, fun ψ _ => by rw [Matrix.mul_zero, zero_act, zero_smul]⟩
  have hsmul : ∀ (c : ℂ) {A : Matrix ι ι ℂ}, A ∈ correctableSet C R →
      c • A ∈ correctableSet C R := by
    intro c A hA
    rw [key] at hA ⊢
    intro r
    obtain ⟨l, hl⟩ := hA r
    exact ⟨c * l, fun ψ hψ => by rw [Matrix.mul_smul, smul_act, hl ψ hψ, smul_smul]⟩
  let S : Submodule ℂ (Matrix ι ι ℂ) :=
    { carrier := correctableSet C R, add_mem' := hadd, zero_mem' := hzero, smul_mem' := hsmul }
  exact ⟨key, ⟨S, rfl⟩, fun A₀ => A₀.2⟩
