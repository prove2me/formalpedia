-- Prove2me | solution 1 for FermiTrotter.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:39:45.827275+00:00
-- url     : https://prove2.me/submissions/ccbda644-dd45-41cb-9074-2644bedfca32

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- A vector lies in the η-electron subspace iff its coordinates vanish off weight `η`. -/
theorem mem_etaSpace_iff {n η : ℕ} (ψ : Vec n) :
    ψ ∈ etaSpace n η ↔ ∀ c : RealTsirelson.Fock n, weight c ≠ η → ψ c = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      intro c hc
      have : c ≠ d := fun h => hc (h ▸ hd)
      simp [basisVec, this]
    | zero => intro c _; simp
    | add x y _ _ hx hy => intro c hc; simp [hx c hc, hy c hc]
    | smul a x _ hx => intro c hc; simp [hx c hc]
  · intro h
    have hψ : ψ = ∑ c, ψ c • basisVec c := by
      ext d
      simp [basisVec, Pi.single_apply]
    rw [hψ]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : weight c = η
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · simp [h c hc]

/-- `X` is number-preserving iff its matrix entries between configurations of different
weight vanish. -/
theorem isNumberPreserving_iff {n : ℕ} (X : Op n) :
    IsNumberPreserving X ↔
      ∀ c c' : RealTsirelson.Fock n, weight c' ≠ weight c → X c' c = 0 := by
  constructor
  · intro h c c' hcc
    have hb : basisVec c ∈ etaSpace n (weight c) := Submodule.subset_span ⟨c, rfl, rfl⟩
    have := (mem_etaSpace_iff _).1 (h _ _ hb) c' hcc
    simpa [act, basisVec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using this
  · intro h η ψ hψ
    rw [mem_etaSpace_iff] at hψ ⊢
    intro c' hc'
    simp only [act, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : weight c = η
    · rw [h c c' (hc ▸ hc'), zero_mul]
    · rw [hψ c hc, mul_zero]


theorem act_mul {n : ℕ} (X Y : Op n) (v : Vec n) : act (X * Y) v = act X (act Y v) := by
  simp [act]

theorem act_smul {n : ℕ} (X : Op n) (c : ℂ) (v : Vec n) : act X (c • v) = c • act X v := by
  simp [act]

theorem inner_act {n : ℕ} (X : Op n) (v w : Vec n) : ⟪w, act X v⟫_ℂ = ⟪act Xᴴ w, v⟫_ℂ := by
  simp [act, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

theorem term_le_bound {n η : ℕ} (X : Op n) (ψ φ : etaStates n η) :
    ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm ψ.1
  rw [ψ.2.2, mul_one] at h
  calc ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ ‖φ.1‖ * ‖act X ψ.1‖ := norm_inner_le_norm _ _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ := by rw [φ.2.2, one_mul]; exact h

theorem inner_sup_le {n η : ℕ} (X : Op n) (ψ : etaStates n η) :
    ⨆ φ : etaStates n η, ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ :=
  Real.iSup_le (fun φ => term_le_bound X ψ φ) (norm_nonneg _)

theorem le_seminorm {n η : ℕ} (X : Op n) (ψ φ : etaStates n η) :
    ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ seminorm η X := by
  refine le_trans ?_ (le_ciSup ⟨_, Set.forall_mem_range.2 (inner_sup_le X)⟩ ψ)
  exact le_ciSup ⟨_, Set.forall_mem_range.2 (term_le_bound X ψ)⟩ φ

theorem seminorm_nonneg {n η : ℕ} (X : Op n) : 0 ≤ seminorm η X :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

theorem seminorm_le {n η : ℕ} (X : Op n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ φ : etaStates n η, ‖⟪φ.1, act X ψ.1⟫_ℂ‖ ≤ C) : seminorm η X ≤ C :=
  Real.iSup_le (fun ψ => Real.iSup_le (fun φ => h ψ φ) hC) hC

theorem norm_act_le_seminorm {n η : ℕ} (X : Op n) (hX : IsNumberPreserving X) (v : Vec n)
    (hv : v ∈ etaSpace n η) : ‖act X v‖ ≤ seminorm η X * ‖v‖ := by
  by_cases h0 : v = 0
  · subst h0; simp [act]
  by_cases h1 : act X v = 0
  · rw [h1, norm_zero]; exact mul_nonneg (seminorm_nonneg X) (norm_nonneg _)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 h0
  have hw0 : 0 < ‖act X v‖ := norm_pos_iff.2 h1
  let ψ : etaStates n η := ⟨(‖v‖⁻¹ : ℂ) • v, Submodule.smul_mem _ _ hv, by
    rw [norm_smul]; simp [hv0.ne']⟩
  let φ : etaStates n η := ⟨(‖act X v‖⁻¹ : ℂ) • act X v, Submodule.smul_mem _ _ (hX η v hv), by
    rw [norm_smul]; simp [hw0.ne']⟩
  have key := le_seminorm X ψ φ
  have hval : ‖⟪φ.1, act X ψ.1⟫_ℂ‖ = ‖act X v‖ / ‖v‖ := by
    simp only [ψ, φ, act_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_mul, norm_inv, Complex.norm_real, RCLike.norm_conj, norm_norm, norm_pow]
    field_simp
    simp
  rw [hval, div_le_iff₀ hv0] at key
  exact key

theorem exists_etaState {n η : ℕ} (hη : η ≤ n) : Nonempty (etaStates n η) := by
  let c : RealTsirelson.Fock n := fun k => if k.val < η then 1 else 0
  have hc : weight c = η := by
    simp only [weight, c]
    rw [show (∑ k : Fin n, ((if k.val < η then (1 : Fin 2) else 0)).val)
        = ∑ k : Fin n, if k.val < η then 1 else 0 by
          refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> rfl]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < η then 1 else 0), Finset.sum_boole,
      Nat.cast_id]
    rw [show (Finset.range n).filter (· < η) = Finset.range η by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp
  exact ⟨⟨basisVec c, Submodule.subset_span ⟨c, hc, rfl⟩, by simp [basisVec]⟩⟩

theorem norm_act_unitary {n : ℕ} (U : Op n) (hU : Uᴴ * U = 1) (v : Vec n) :
    ‖act U v‖ = ‖v‖ := by
  have h : ⟪act U v, act U v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_act, ← act_mul, hU]; simp [act]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem seminorm_unitary_le {n η : ℕ} (U X W : Op n) (hU : IsNumberPreserving U)
    (hW : IsNumberPreserving W) (hU1 : U * Uᴴ = 1) (hW1 : Wᴴ * W = 1) :
    seminorm η (U * X * W) ≤ seminorm η X := by
  have hUa : IsNumberPreserving Uᴴ := by
    rw [isNumberPreserving_iff] at hU ⊢
    intro c c' h
    simp [Matrix.conjTranspose_apply, hU c' c (Ne.symm h)]
  refine seminorm_le _ (seminorm_nonneg X) fun ψ φ => ?_
  let ψ' : etaStates n η := ⟨act W ψ.1, hW η _ ψ.2.1, by rw [norm_act_unitary W hW1, ψ.2.2]⟩
  let φ' : etaStates n η := ⟨act Uᴴ φ.1, hUa η _ φ.2.1, by
    rw [norm_act_unitary Uᴴ (by rw [Matrix.conjTranspose_conjTranspose, hU1]), φ.2.2]⟩
  have : ⟪φ.1, act (U * X * W) ψ.1⟫_ℂ = ⟪φ'.1, act X ψ'.1⟫_ℂ := by
    simp only [φ', ψ', act_mul, inner_act U]
  rw [this]
  exact le_seminorm X ψ' φ'

theorem seminorm_conjTranspose_le {n η : ℕ} (X : Op n) : seminorm η Xᴴ ≤ seminorm η X := by
  refine seminorm_le _ (seminorm_nonneg X) fun ψ φ => ?_
  rw [inner_act, Matrix.conjTranspose_conjTranspose, norm_inner_symm]
  exact le_seminorm X φ ψ

end FermiTrotter

open FermiTrotter in
theorem solution (n η : ℕ) (hη : η ≤ n) :
    (∀ (X : Op n) (lam : ℂ), IsNumberPreserving X → seminorm η (lam • X) = ‖lam‖ * seminorm η X) ∧
    (∀ X Y : Op n, IsNumberPreserving X → IsNumberPreserving Y →
      seminorm η (X + Y) ≤ seminorm η X + seminorm η Y) ∧
    (∀ X Y : Op n, IsNumberPreserving X → IsNumberPreserving Y →
      seminorm η (X * Y) ≤ seminorm η X * seminorm η Y) ∧
    seminorm η (1 : Op n) = 1 ∧
    (∀ U X W : Op n, IsNumberPreserving U → IsNumberPreserving X → IsNumberPreserving W →
      U ∈ Matrix.unitaryGroup (RealTsirelson.Fock n) ℂ →
      W ∈ Matrix.unitaryGroup (RealTsirelson.Fock n) ℂ →
      seminorm η (U * X * W) = seminorm η X) ∧
    (∀ X : Op n, IsNumberPreserving X → seminorm η Xᴴ = seminorm η X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X lam _
    have h : ∀ ψ φ : etaStates n η,
        ‖⟪φ.1, act (lam • X) ψ.1⟫_ℂ‖ = ‖lam‖ * ‖⟪φ.1, act X ψ.1⟫_ℂ‖ := by
      intro ψ φ
      have : act (lam • X) ψ.1 = lam • act X ψ.1 := by simp [act]
      rw [this, inner_smul_right, norm_mul]
    simp only [seminorm, h, Real.mul_iSup_of_nonneg (norm_nonneg lam)]
  · intro X Y _ _
    refine seminorm_le _ (add_nonneg (seminorm_nonneg X) (seminorm_nonneg Y)) fun ψ φ => ?_
    have : act (X + Y) ψ.1 = act X ψ.1 + act Y ψ.1 := by simp [act]
    rw [this, inner_add_right]
    exact (norm_add_le _ _).trans (add_le_add (le_seminorm X ψ φ) (le_seminorm Y ψ φ))
  · intro X Y hX hY
    refine seminorm_le _ (mul_nonneg (seminorm_nonneg X) (seminorm_nonneg Y)) fun ψ φ => ?_
    calc ‖⟪φ.1, act (X * Y) ψ.1⟫_ℂ‖ ≤ ‖φ.1‖ * ‖act X (act Y ψ.1)‖ := by
          rw [act_mul]; exact norm_inner_le_norm _ _
      _ ≤ 1 * (seminorm η X * (seminorm η Y * ‖ψ.1‖)) := by
          rw [φ.2.2]
          gcongr
          refine (norm_act_le_seminorm X hX _ (hY η _ ψ.2.1)).trans ?_
          gcongr
          · exact seminorm_nonneg X
          · exact norm_act_le_seminorm Y hY _ ψ.2.1
      _ = seminorm η X * seminorm η Y := by rw [ψ.2.2]; ring
  · refine le_antisymm (seminorm_le _ zero_le_one fun ψ φ => ?_) ?_
    · have : act 1 ψ.1 = ψ.1 := by simp [act]
      rw [this]
      exact (norm_inner_le_norm _ _).trans (by rw [φ.2.2, ψ.2.2, one_mul])
    · obtain ⟨ψ⟩ := exists_etaState hη
      have h := le_seminorm (1 : Op n) ψ ψ
      have : act 1 ψ.1 = ψ.1 := by simp [act]
      rw [this, inner_self_eq_norm_sq_to_K, ψ.2.2] at h
      simpa using h
  · intro U X W hU _ hW hUu hWu
    have hUu' : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hUu
    have hWu' : Wᴴ * W = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hWu
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hUu hWu
    have hUa : IsNumberPreserving Uᴴ := by
      rw [isNumberPreserving_iff] at hU ⊢
      intro c c' h
      simp [Matrix.conjTranspose_apply, hU c' c (Ne.symm h)]
    have hWa : IsNumberPreserving Wᴴ := by
      rw [isNumberPreserving_iff] at hW ⊢
      intro c c' h
      simp [Matrix.conjTranspose_apply, hW c' c (Ne.symm h)]
    refine le_antisymm (seminorm_unitary_le U X W hU hW hUu hWu') ?_
    have hX : X = Uᴴ * (U * X * W) * Wᴴ := by
      calc X = (Uᴴ * U) * X * (W * Wᴴ) := by rw [hUu', hWu, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * X * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hX]
    exact seminorm_unitary_le Uᴴ _ Wᴴ hUa hWa (by rw [Matrix.conjTranspose_conjTranspose, hUu']) (by rw [Matrix.conjTranspose_conjTranspose, hWu])
  · intro X _
    refine le_antisymm (seminorm_conjTranspose_le X) ?_
    simpa using seminorm_conjTranspose_le (η := η) Xᴴ
