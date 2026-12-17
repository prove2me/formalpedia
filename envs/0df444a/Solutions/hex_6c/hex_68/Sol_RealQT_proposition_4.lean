-- Prove2me | solution 1 for RealQT.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:16:45.500844+00:00
-- url     : https://prove2.me/submissions/874b7cf0-9c88-48d2-93a8-046fdb47ac17

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Theorems.hex_8d.hex_db.Thm_RealQT_proposition_A_2

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-- `Γ̄` is injective: the entries `((0,i),(0,j))` and `((1,i),(0,j))` of `Γ̄{A}` are `Re A_{ij}` and
`Im A_{ij}`. -/
private lemma stdMap_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (stdMap : Matrix ι ι ℂ → Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) := by
  intro A B h
  ext i j
  apply Complex.ext
  · have := congrFun (congrFun h (0, i)) (0, j)
    simpa [stdMap, I2, J2, Matrix.kroneckerMap_apply] using this
  · have := congrFun (congrFun h (1, i)) (0, j)
    simpa [stdMap, I2, J2, Matrix.kroneckerMap_apply] using this

theorem solution (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ M E : Matrix ι ι ℂ →ₗ[ℝ] Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ,
      Function.Injective M ∧ Function.Injective E ∧
      (∀ ρ : Matrix ι ι ℂ, IsDensity ρ → IsDensity (M ρ)) ∧
      (∀ A : Matrix ι ι ℂ, IsEffect A → IsEffect (E A)) ∧
      (∀ (α : Type) [Fintype α] (F : α → Matrix ι ι ℂ), IsPOVM F → IsPOVM (fun a => E (F a))) ∧
      ∀ ρ A : Matrix ι ι ℂ, IsDensity ρ → A.IsHermitian → (ρ * A).trace.re = (M ρ * E A).trace := by
  obtain ⟨hlin, -, hstar, hpsd, hone, htr, htr2⟩ := proposition_A_2 (ι := ι)
  -- `Γ̄` as a real-linear map
  let G : Matrix ι ι ℂ →ₗ[ℝ] Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
    { toFun := stdMap
      map_add' := fun A B => by simpa using hlin A B 1 1
      map_smul' := fun c A => by simpa using hlin A 0 c 0 }
  have hG : ∀ A, G A = stdMap A := fun _ => rfl
  have hGinj : Function.Injective G := stdMap_injective
  refine ⟨(1 / 2 : ℝ) • G, G, ?_, hGinj, ?_, ?_, ?_, ?_⟩
  · -- `M = ½ Γ̄` is injective
    intro A B h
    apply hGinj
    have h' : (1 / 2 : ℝ) • G A = (1 / 2 : ℝ) • G B := h
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • G A) = (2 : ℝ) • ((1 / 2 : ℝ) • G B) := by rw [h']
    simpa [smul_smul] using h2
  · -- states go to states
    intro ρ ⟨hρpsd, hρtr⟩
    refine ⟨?_, ?_⟩
    · show ((1 / 2 : ℝ) • G ρ).PosSemidef
      exact (hpsd ρ hρpsd).smul (by norm_num)
    · show ((1 / 2 : ℝ) • G ρ).trace = 1
      have h1 := htr ρ hρpsd.isHermitian
      rw [hρtr] at h1
      have h2 : ((stdMap ρ).trace / 2 : ℝ) = 1 := by exact_mod_cast h1.symm
      rw [Matrix.trace_smul, hG, smul_eq_mul]
      linarith
  · -- effects go to effects
    intro A ⟨hA0, hA1⟩
    refine ⟨hpsd A hA0, ?_⟩
    have h1 : 1 - G A = G (1 - A) := by rw [map_sub, hG 1, hone]
    rw [h1]
    exact hpsd _ hA1
  · -- POVMs go to POVMs
    intro α _ F ⟨hF0, hF1⟩
    refine ⟨fun a => hpsd _ (hF0 a), ?_⟩
    rw [← map_sum, hF1, hG, hone]
  · -- the Born rule is preserved
    intro ρ A ⟨hρpsd, _⟩ hA
    have hρ : ρ.IsHermitian := hρpsd.isHermitian
    have h1 := htr2 ρ A hρ hA
    rw [hρ.eq, ← hstar, hρ.eq] at h1
    show (ρ * A).trace.re = ((1 / 2 : ℝ) • G ρ * G A).trace
    rw [h1, Complex.ofReal_re, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hG, hG]
    ring
