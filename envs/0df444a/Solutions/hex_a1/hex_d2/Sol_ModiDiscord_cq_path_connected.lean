-- Prove2me | solution 1 for ModiDiscord.cq_path_connected
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:38:36.329239+00:00
-- url     : https://prove2.me/submissions/9805bec5-b6ca-4f96-8b30-f79369d89a21

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace CQPathAux

open QAlgorithms NoLocalBroadcast.Broadcast

theorem pd_psd {I : Type*} [Fintype I] (psi : EuclideanSpace ℂ I) :
    (pureDensity psi).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp psi)

theorem pd_trace {I : Type*} [Fintype I] (psi : EuclideanSpace ℂ I) :
    (pureDensity psi).trace = ((‖psi‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj']
  push_cast
  rfl

theorem pd_cont {I : Type*} [Fintype I] :
    Continuous (fun v : EuclideanSpace ℂ I => pureDensity v) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [pureDensity, Matrix.of_apply]
  have h : ∀ c : I, Continuous fun v : EuclideanSpace ℂ I => v c := fun c =>
    (EuclideanSpace.proj c).continuous
  exact (h a).mul (Complex.continuous_conj.comp (h b))

theorem cq_mem {A B : Type} [Fintype A] [Fintype B] {k : ℕ}
    (e : Fin k → EuclideanSpace ℂ A) (p : Fin k → ℝ) (σ : Fin k → Matrix B B ℂ)
    (he : Orthonormal ℂ e) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hσ : ∀ i, IsDensityMatrix (σ i)) :
    IsDensityMatrix (∑ i, (p i : ℂ) • (pureDensity (e i) ⊗ₖ σ i)) ∧
      IsClassicalQuantum (∑ i, (p i : ℂ) • (pureDensity (e i) ⊗ₖ σ i)) := by
  refine ⟨⟨?_, ?_⟩, k, e, p, σ, he, hp, hs, hσ, rfl⟩
  · refine Matrix.posSemidef_sum _ fun i _ => ?_
    exact ((pd_psd _).kronecker (hσ i).1).smul (by exact_mod_cast hp i)
  · simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, pd_trace, he.1,
      (hσ _).2, smul_eq_mul]
    simp only [one_pow, Complex.ofReal_one, mul_one]
    exact_mod_cast hs

theorem density_comb {B : Type} [Fintype B] (σ τ : Matrix B B ℂ) (hσ : IsDensityMatrix σ)
    (hτ : IsDensityMatrix τ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsDensityMatrix (((1 - t : ℝ) : ℂ) • σ + ((t : ℝ) : ℂ) • τ) := by
  refine ⟨(hσ.1.smul (by exact_mod_cast sub_nonneg.mpr h1)).add
    (hτ.1.smul (by exact_mod_cast h0)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσ.2, hτ.2]
  push_cast; ring

end CQPathAux

open QAlgorithms NoLocalBroadcast.Broadcast CQPathAux in
theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] [Nonempty B] :
    IsPathConnected {χ : Matrix (A × B) (A × B) ℂ |
      QAlgorithms.IsDensityMatrix χ ∧ NoLocalBroadcast.Broadcast.IsClassicalQuantum χ} := by
  set S := {χ : Matrix (A × B) (A × B) ℂ |
      QAlgorithms.IsDensityMatrix χ ∧ NoLocalBroadcast.Broadcast.IsClassicalQuantum χ} with hS
  let b0 : B := Classical.arbitrary B
  let τ : Matrix B B ℂ := pureDensity (EuclideanSpace.single b0 1)
  have hτ : IsDensityMatrix τ := ⟨pd_psd _, by rw [pd_trace]; simp⟩
  let g : EuclideanSpace ℂ A → Matrix (A × B) (A × B) ℂ := fun v => pureDensity v ⊗ₖ τ
  have hg : Continuous g := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    simp only [g, Matrix.kroneckerMap_apply]
    exact ((continuous_apply y.1).comp ((continuous_apply x.1).comp pd_cont)).mul
      continuous_const
  have hgS : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℂ A) 1, g v ∈ S := by
    intro v hv
    have hv' : ‖v‖ = 1 := by simpa using hv
    have := cq_mem (k := 1) (fun _ => v) (fun _ => 1) (fun _ => τ)
      ⟨fun _ => hv', fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      (fun _ => zero_le_one) (by simp) (fun _ => hτ)
    simp at this; exact this
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ A) := by
    rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace]
    have : 0 < Fintype.card A := Fintype.card_pos
    exact_mod_cast (by omega : 1 < 2 * Fintype.card A)
  have hT : IsPathConnected (g '' Metric.sphere (0 : EuclideanSpace ℂ A) 1) :=
    (isPathConnected_sphere hrank 0 zero_le_one).image hg
  have hTS : g '' Metric.sphere (0 : EuclideanSpace ℂ A) 1 ⊆ S := by
    rintro _ ⟨v, hv, rfl⟩; exact hgS v hv
  -- every point of S is joined in S to a point of the image of the sphere
  have key : ∀ χ ∈ S, ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℂ A) 1, JoinedIn S χ (g v) := by
    rintro χ ⟨-, k, e, p, σ, he, hp, hs, hσ, rfl⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hs
      · exact h
    let i0 : Fin k := ⟨0, hk⟩
    refine ⟨e i0, by simpa using he.1 i0, ?_⟩
    let q : ℝ → Fin k → ℝ := fun t i => (1 - t) * p i + t * (if i = i0 then 1 else 0)
    let st : ℝ → Fin k → Matrix B B ℂ := fun t i => ((1 - t : ℝ) : ℂ) • σ i + ((t : ℝ) : ℂ) • τ
    let f : ℝ → Matrix (A × B) (A × B) ℂ := fun t =>
      ∑ i, (q t i : ℂ) • (pureDensity (e i) ⊗ₖ st t i)
    refine JoinedIn.ofLine (f := f) ?_ ?_ ?_ ?_
    · apply Continuous.continuousOn
      refine continuous_finsetSum _ fun i _ => ?_
      refine (Complex.continuous_ofReal.comp (by fun_prop)).smul ?_
      refine continuous_pi fun x => continuous_pi fun y => ?_
      simp only [st, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    · simp [f, q, st]
    · simp [f, q, st, g, i0, ite_smul, Finset.sum_ite_eq']
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine cq_mem e (q t) (st t) he (fun i => ?_) ?_ (fun i => density_comb _ _ (hσ i) hτ ht0 ht1)
      · have := hp i
        have : 0 ≤ (if i = i0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        simp only [q]; nlinarith
      · simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        ring
  rw [isPathConnected_iff]
  obtain ⟨u, hu⟩ : (Metric.sphere (0 : EuclideanSpace ℂ A) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  refine ⟨⟨g u, hgS u hu⟩, fun x hx y hy => ?_⟩
  obtain ⟨v, hv, hxv⟩ := key x hx
  obtain ⟨w, hw, hyw⟩ := key y hy
  exact hxv.trans (((hT.joinedIn _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩).mono hTS).trans hyw.symm)
