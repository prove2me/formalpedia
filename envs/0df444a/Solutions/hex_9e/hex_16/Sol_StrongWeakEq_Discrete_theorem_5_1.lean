-- Prove2me | solution 1 for StrongWeakEq.Discrete.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:03:52.11556+00:00
-- url     : https://prove2.me/submissions/db9e7a35-7529-46e2-b95c-84fe3ade7c6f

import Mathlib
import Definitions.hex_15.hex_8f.Def_StrongWeakEq_Discrete_BestResponse
import Theorems.hex_42.hex_b4.Thm_StrongWeakEq_Discrete_best_response
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point

open Filter Topology

open StrongWeakEq.Discrete Kakutani1941.FixedPoint in
theorem solution {N : ℕ} {A : Fin N → Set (Fin N → ℝ)} {κ : ℕ → Fin N → (Fin N → ℝ) → ℝ}
    (hS : DStanding A κ) (hne : ∀ i, (A i).Nonempty)
    (hconv : ∀ i, Convex ℝ (A i)) (hclosed : ∀ i, IsClosed (A i))
    (hconc : ∀ i, ConcaveOn ℝ (Simplex N) (κ 0 i)) :
    ∃ us, IsDEquilibrium A κ us := by
  obtain ⟨hBR, hUSC⟩ := best_response hS hne hconv hclosed hconc
  -- `V(i, u ⊗₁ u) = V(i, u)`: following `u` after a first step with `u`
  have hself : ∀ u ∈ DControls A, ∀ i, dConcatValue κ u u i = dValue κ u i := by
    intro u hu i
    have hstoch : u ∈ Matrix.rowStochastic ℝ (Fin N) :=
      Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun j k => (hS.rows j (hu j)).1 k, fun j => (hS.rows j (hu j)).2⟩
    have hpow : ∀ t : ℕ, u ^ t ∈ Matrix.rowStochastic ℝ (Fin N) :=
      fun t => Submonoid.pow_mem _ hstoch t
    obtain ⟨b, hb, hbd⟩ := hS.summ
    have hsum : Summable (fun t : ℕ => ∑ j, (u ^ t) i j * κ t j (u j)) := by
      apply Summable.of_norm_bounded (g := fun t : ℕ => (N : ℝ) * b t) (hb.mul_left (N : ℝ))
      intro t
      rw [Real.norm_eq_abs]
      calc |∑ k, (u ^ t) i k * κ t k (u k)|
          ≤ ∑ k, |(u ^ t) i k * κ t k (u k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, b t := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul]
            have h0 : 0 ≤ (u ^ t) i k := Matrix.nonneg_of_mem_rowStochastic (hpow t)
            have h1 : (u ^ t) i k ≤ 1 := Matrix.le_one_of_mem_rowStochastic (hpow t)
            have h2 := hbd t k (u k) (hS.rows k (hu k))
            rw [abs_of_nonneg h0]
            nlinarith [abs_nonneg (κ t k (u k))]
        _ = (N : ℝ) * b t := by simp
    unfold dConcatValue dValue
    rw [hsum.tsum_eq_zero_add]
    congr 1
    · simp [Matrix.one_apply]
    · apply tsum_congr
      intro t
      rw [pow_succ']
  -- the control set `𝒜`
  have hDclosed : IsClosed (DControls A) := by
    have : DControls A = ⋂ i, (fun u : Matrix (Fin N) (Fin N) ℝ => u i) ⁻¹' (A i) := by
      ext u; simp [DControls]
    rw [this]
    exact isClosed_iInter fun i => (hclosed i).preimage (continuous_apply i)
  have hDcomp : IsCompact (DControls A) := by
    have hP : IsCompact (Set.pi Set.univ (fun _ : Fin N => Simplex N) :
        Set (Fin N → Fin N → ℝ)) :=
      isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ (Fin N)
    exact hP.of_isClosed_subset hDclosed fun u hu i _ => hS.rows i (hu i)
  have hDconv : Convex ℝ (DControls A) := fun x hx y hy a b ha hb hab i =>
    hconv i (hx i) (hy i) ha hb hab
  -- linear homeomorphism `ℝ^{N×N} ≅ EuclideanSpace ℝ (Fin (N*N))`
  let e := (finProdFinEquiv : Fin N × Fin N ≃ Fin (N * N))
  let g : EuclideanSpace ℝ (Fin (N * N)) → Matrix (Fin N) (Fin N) ℝ :=
    fun x => Matrix.of fun i j => x (e (i, j))
  let f : Matrix (Fin N) (Fin N) ℝ → EuclideanSpace ℝ (Fin (N * N)) :=
    fun u => WithLp.toLp 2 (fun k => u (e.symm k).1 (e.symm k).2)
  have hgf : ∀ u, g (f u) = u := by
    intro u; ext i j; simp [g, f]
  have hg : Continuous g := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact PiLp.continuous_apply 2 _ (e (i, j))
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    exact (continuous_id.matrix_elem _ _)
  have hglin : ∀ (x y : EuclideanSpace ℝ (Fin (N * N))) (a b : ℝ),
      g (a • x + b • y) = a • g x + b • g y := by
    intro x y a b; ext i j; simp [g]
  have hpre_conv : ∀ s : Set (Matrix (Fin N) (Fin N) ℝ), Convex ℝ s → Convex ℝ (g ⁻¹' s) := by
    intro s hs x hx y hy a b ha hb hab
    show g (a • x + b • y) ∈ s
    rw [hglin]
    exact hs hx hy ha hb hab
  let S : Set (EuclideanSpace ℝ (Fin (N * N))) := g ⁻¹' DControls A
  let Φ : EuclideanSpace ℝ (Fin (N * N)) → Set (EuclideanSpace ℝ (Fin (N * N))) :=
    fun x => g ⁻¹' dBestResponse A κ (g x)
  have hSb : Bornology.IsBounded S := by
    refine ((hDcomp.image hf).isBounded).subset ?_
    intro x hx
    refine ⟨g x, hx, ?_⟩
    ext k; simp [g, f]
  have hSc : IsClosed S := hDclosed.preimage hg
  have hSv : Convex ℝ S := hpre_conv _ hDconv
  have hSn : S.Nonempty := by
    choose α hα using hne
    refine ⟨f (Matrix.of α), ?_⟩
    show g (f (Matrix.of α)) ∈ DControls A
    rw [hgf]
    exact hα
  have hΦ : ∀ x ∈ S, IsClosedConvexSubset S (Φ x) := by
    intro x hx
    obtain ⟨_, hcl, hcv, hsub⟩ := hBR (g x) hx
    exact ⟨fun y hy => hsub hy, hcl.preimage hg, hpre_conv _ hcv⟩
  have hΦne : ∀ x ∈ S, (Φ x).Nonempty := by
    intro x hx
    obtain ⟨w, hw⟩ := (hBR (g x) hx).1
    refine ⟨f w, ?_⟩
    show g (f w) ∈ dBestResponse A κ (g x)
    rw [hgf]
    exact hw
  have husc : IsUpperSemicontinuous S Φ := by
    intro x y x₀ y₀ hx hx₀ hxl hy hyl
    exact hUSC (fun n => g (x n)) (fun n => g (y n)) (g x₀) (g y₀) hx hx₀
      ((hg.tendsto x₀).comp hxl) hy ((hg.tendsto y₀).comp hyl)
  obtain ⟨x₀, hx₀S, hx₀Φ⟩ := kakutani_fixed_point hSb hSc hSv hSn Φ hΦ hΦne husc
  refine ⟨g x₀, hx₀S, fun i u hu => ?_⟩
  rw [← hself (g x₀) hx₀S i]
  exact hx₀Φ.2 i u hu
