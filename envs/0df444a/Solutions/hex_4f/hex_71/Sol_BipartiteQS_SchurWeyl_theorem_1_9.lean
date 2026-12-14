-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.theorem_1_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:36:12.851848+00:00
-- url     : https://prove2.me/submissions/50e900e6-c577-4df5-b3b0-57aebd9aae43

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions

set_option autoImplicit false

open Matrix
open BipartiteQS.SchurWeyl

namespace P2M_4f7162ff

open Complex Filter Topology
open scoped ComplexOrder

theorem key (d n : ℕ)
    (ρ : Matrix.GeneralLinearGroup (Fin d) ℂ →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : IsHolomorphicRep ρ) (S : Submodule ℂ (Fin n → ℂ))
    (hS : ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S, ρ (Unitary.toUnits u) *ᵥ v ∈ S)
    (g : Matrix.GeneralLinearGroup (Fin d) ℂ) (v : Fin n → ℂ) (hv : v ∈ S) :
    ρ g *ᵥ v ∈ S := by
  obtain ⟨F, hFd, hF⟩ := hρ
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  set A : Matrix (Fin d) (Fin d) ℂ := (g : Matrix (Fin d) (Fin d) ℂ) with hAdef
  have hAunit : IsUnit A := g.isUnit
  have hpd : (Aᴴ * A).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit hAunit)
  set hH := hpd.1 with hHdef
  set μ : Fin d → ℝ := hH.eigenvalues with hμdef
  have hμpos : ∀ k, 0 < μ k := fun k => hpd.eigenvalues_pos k
  set V : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hVdef
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have hspec : Aᴴ * A = V * diagonal (fun k => ((μ k : ℝ) : ℂ)) * star V := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let e : ℂ → Fin d → ℂ := fun z k => Complex.exp ((z - 1) * ((Real.log (μ k) / 2 : ℝ) : ℂ))
  let γ : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z => A * V * diagonal (e z) * star V
  have hVunit : IsUnit V := ⟨⟨V, star V, hVV', hVV⟩, rfl⟩
  have hVsunit : IsUnit (star V) := ⟨⟨star V, V, hVV, hVV'⟩, rfl⟩
  have hγunit : ∀ z, IsUnit (γ z) := by
    intro z
    have hD : IsUnit (diagonal (e z)) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro k
      exact (Complex.exp_ne_zero _).isUnit
    exact ((hAunit.mul hVunit).mul hD).mul hVsunit
  have hγ1 : γ 1 = A := by
    have he1 : e 1 = fun _ => 1 := by funext k; simp [e]
    show A * V * diagonal (e 1) * star V = A
    rw [he1, diagonal_one, Matrix.mul_one, Matrix.mul_assoc, hVV', Matrix.mul_one]
  have hek : ∀ (t : ℝ) k, star (e (I * t) k) * ((μ k : ℝ) : ℂ) * e (I * t) k = 1 := by
    intro t k
    have hre : ((I * (t:ℂ) - 1) * ((Real.log (μ k) / 2 : ℝ) : ℂ)).re = -(Real.log (μ k) / 2) := by
      simp
    simp only [e]
    rw [mul_right_comm, Complex.star_def, Complex.conj_mul', Complex.norm_exp, hre]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    calc Real.exp (-(Real.log (μ k) / 2)) ^ 2 * μ k
        = Real.exp (-(Real.log (μ k) / 2)) ^ 2 * Real.exp (Real.log (μ k)) := by
          rw [Real.exp_log (hμpos k)]
      _ = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          have : -(Real.log (μ k) / 2) + -(Real.log (μ k) / 2) + Real.log (μ k) = 0 := by ring
          rw [this, Real.exp_zero]
  have hγU : ∀ t : ℝ, γ (I * t) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    intro t
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : star (γ (I * t)) * γ (I * t) =
        V * (star (diagonal (e (I * t))) * (star V * (Aᴴ * A) * V) * diagonal (e (I * t))) *
          star V := by
      simp only [γ, star_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h2 : star V * (Aᴴ * A) * V = diagonal (fun k => ((μ k : ℝ) : ℂ)) := by
      rw [hspec]
      calc star V * (V * diagonal (fun k => ((μ k : ℝ) : ℂ)) * star V) * V
          = (star V * V) * diagonal (fun k => ((μ k : ℝ) : ℂ)) * (star V * V) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun k => ((μ k : ℝ) : ℂ)) := by
            rw [hVV, Matrix.one_mul, Matrix.mul_one]
    have h3 : star (diagonal (e (I * t))) * diagonal (fun k => ((μ k : ℝ) : ℂ)) *
        diagonal (e (I * t)) = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, diagonal_mul_diagonal,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext k
      exact hek t k
    rw [h1, h2, h3, Matrix.mul_one, hVV']
  have hγentry : ∀ z i j, γ z i j = ∑ k, (A * V) i k * e z k * (star V) k j := by
    intro z i j
    simp only [γ]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  let γ' : ℂ → (Fin d → Fin d → ℂ) := fun z i j => γ z i j
  have hγdiff : Differentiable ℂ γ' := by
    rw [differentiable_pi]
    intro i
    rw [differentiable_pi]
    intro j
    simp only [γ', hγentry, e]
    fun_prop
  let Γ : ℂ → Matrix.GeneralLinearGroup (Fin d) ℂ := fun z => (hγunit z).unit
  have hΓ : ∀ z, (Γ z : Matrix (Fin d) (Fin d) ℂ) = γ z := fun z => IsUnit.unit_spec _
  let H : ℂ → ℂ := fun z => φ (fun i => ∑ j, F (γ' z) i j * v j)
  have hopen : IsOpen {M : Fin d → Fin d → ℂ | (Matrix.of M).det ≠ 0} := by
    have hc : Continuous (fun M : Fin d → Fin d → ℂ => (Matrix.of M).det) :=
      Continuous.matrix_det (A := fun M : Fin d → Fin d → ℂ => Matrix.of M) continuous_id
    exact isOpen_ne_fun hc continuous_const
  have hFγ : Differentiable ℂ (fun z => F (γ' z)) := by
    intro z
    have hmem : γ' z ∈ {M : Fin d → Fin d → ℂ | (Matrix.of M).det ≠ 0} := by
      show (Matrix.of (γ' z)).det ≠ 0
      have : Matrix.of (γ' z) = γ z := rfl
      rw [this]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (hγunit z)).ne_zero
    exact (hFd.differentiableAt (hopen.mem_nhds hmem)).comp z (hγdiff z)
  have hw : Differentiable ℂ (fun z => fun i => ∑ j, F (γ' z) i j * v j) := by
    rw [differentiable_pi]
    intro i
    have hij : ∀ j, Differentiable ℂ (fun z => F (γ' z) i j) := fun j =>
      differentiable_pi.1 (differentiable_pi.1 hFγ i) j
    exact Differentiable.fun_sum (fun j _ => (hij j).mul_const (v j))
  have hHdiff : Differentiable ℂ H := by
    have := (LinearMap.toContinuousLinearMap φ).differentiable.comp hw
    exact this
  have hHval : ∀ z, H z = φ (ρ (Γ z) *ᵥ v) := by
    intro z
    have h := hF (Γ z)
    have hγ'Γ : γ' z = fun i j => (Γ z : Matrix (Fin d) (Fin d) ℂ) i j := by
      simp only [γ', hΓ]
    simp only [H, hγ'Γ, h]
    rfl
  have hHzero : ∀ t : ℝ, H (I * t) = 0 := by
    intro t
    rw [hHval]
    apply hφ
    have hu : Γ (I * t) = Unitary.toUnits ⟨γ (I * t), hγU t⟩ := by
      apply Units.ext
      rw [hΓ]
      rfl
    rw [hu]
    exact hS _ v hv
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), H z = 0 := by
    have ht : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous (fun t : ℝ => I * (t : ℂ)) := by fun_prop
        have h0 : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝 0) (𝓝 0) := by
          simpa using hc.tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    exact ht.frequently (Filter.Frequently.of_forall fun t => hHzero t)
  have hall : Set.EqOn H 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (fun z _ => hHdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 0) hfreq
  have h1 := hall (Set.mem_univ 1)
  rw [hHval] at h1
  have : Γ 1 = g := Units.ext (by rw [hΓ, hγ1])
  rw [this] at h1
  exact h1

end P2M_4f7162ff

theorem solution (d n : ℕ)
    (ρ : Matrix.GeneralLinearGroup (Fin d) ℂ →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : IsHolomorphicRep ρ) :
    (matRep (restrictU ρ)).IsIrreducible ↔ (matRep ρ).IsIrreducible := by
  have hmat : ∀ g v, matRep ρ g v = ρ g *ᵥ v := by intro g v; rfl
  have hmatU : ∀ u v, matRep (restrictU ρ) u v = ρ (Unitary.toUnits u) *ᵥ v := by
    intro u v; rfl
  let e : Subrepresentation (matRep ρ) ≃o Subrepresentation (matRep (restrictU ρ)) :=
    { toFun := fun σ => ⟨σ.toSubmodule, fun u v hv => by
          rw [hmatU]; exact (hmat _ _) ▸ σ.apply_mem_toSubmodule _ hv⟩
      invFun := fun τ => ⟨τ.toSubmodule, fun g v hv => by
          rw [hmat]
          exact P2M_4f7162ff.key d n ρ hρ τ.toSubmodule
            (fun u w hw => (hmatU u w) ▸ τ.apply_mem_toSubmodule u hw) g v hv⟩
      left_inv := fun σ => rfl
      right_inv := fun τ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.symm
