-- Prove2me | solution 1 for DeGiorgi.sobolev_chain_rule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:58:52.554388+00:00
-- url     : https://prove2.me/submissions/15d9dfa2-e153-4a4b-96f4-77a9b7d18f91

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Theorems.hex_19.hex_35.Thm_DeGiorgi_sobolev_chain_rule_unitBall
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_d3.hex_7e.Thm_DeGiorgi_MemW1pWitness_ae_eq

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem sobolev_chain_rule_ball
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball x₀ R))
    {i : Fin d}
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * hw.weakGrad x i)
      (fun x => Φ (u x))
      (Metric.ball x₀ R) := by
  set hwU := hw.rescale_to_unitBall hR with hwU_def
  -- hwU is a witness for ũ(z) = u(x₀ + R·z) on ball(0,1),
  -- with hwU.weakGrad z i = R * hw.weakGrad (x₀ + R·z) i.
  have hUB := sobolev_chain_rule_unitBall hwU i Φ hΦ hΦ0 hΦ'_bdd
  -- hUB : HasWeakPartialDeriv' i
  --   (fun z => deriv Φ (u(x₀+R·z)) * hwU.weakGrad z i) (fun z => Φ(u(x₀+R·z))) (ball 0 1)
  have cov_helper : ∀ f : E → ℝ,
      ∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) =
        (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ R, f x := by
    intro f
    open scoped Pointwise in
    have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
      (Metric.ball (0 : E) 1) hR
    open scoped Pointwise in
    rw [show R • Metric.ball (0 : E) 1 = Metric.ball (0 : E) R from by
      rw [smul_unitBall hR.ne']
      simp [Real.norm_of_nonneg hR.le]] at hscale
    rw [hscale]
    congr 1
    rw [show Metric.ball x₀ R = (x₀ + ·) '' Metric.ball (0 : E) R from by simp]
    exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) R)).symm
  intro φ hφ hφ_cs hφ_supp
  set T := fun z : E => x₀ + R • z with hT_def
  set ψ : E → ℝ := fun z => φ (x₀ + R • z) with hψ_def
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ.comp (contDiff_const.add ((contDiff_const_smul R).comp contDiff_id))
  have hψ_cs : HasCompactSupport ψ := by
    set h : E ≃ₜ E := (Homeomorph.smulOfNeZero R (hR.ne')).trans (Homeomorph.addLeft x₀)
    exact (show ψ = φ ∘ h from by
      ext z; simp [ψ, h, Homeomorph.smulOfNeZero, Homeomorph.addLeft]) ▸
      hφ_cs.comp_homeomorph h
  have hψ_supp : tsupport ψ ⊆ Metric.ball (0 : E) 1 := by
    intro z hz
    have hcont : Continuous T := continuous_const.add (continuous_const_smul R)
    have h2 := hφ_supp ((tsupport_comp_subset_preimage φ hcont) hz)
    rw [Metric.mem_ball] at h2 ⊢
    rw [dist_zero_right]
    rw [dist_eq_norm] at h2
    have : x₀ + R • z - x₀ = R • z := by abel
    rw [this, norm_smul, Real.norm_of_nonneg hR.le] at h2
    rwa [show R * ‖z‖ < R ↔ ‖z‖ < 1 from by constructor <;> intro hh <;> nlinarith] at h2
  have hUB_applied := hUB ψ hψ_smooth hψ_cs hψ_supp
  -- hUB_applied :
  --   ∫ z in ball 0 1, Φ(u(x₀+R·z)) * (fderiv ℝ ψ z)(single i 1)
  --     = -∫ z in ball 0 1, (Φ'(u(x₀+R·z)) * hwU.weakGrad z i) * ψ z
  -- ψ = φ ∘ T where T z = x₀ + R·z, so fderiv ψ z = fderiv φ (T z) ∘ (R · id).
  -- Hence (fderiv ψ z)(single i 1) = R * (fderiv φ (T z))(single i 1).
  have hfderiv_ψ : ∀ z : E, (fderiv ℝ ψ z) (EuclideanSpace.single i 1) =
      R * (fderiv ℝ φ (x₀ + R • z)) (EuclideanSpace.single i 1) := by
    intro z
    have hT_fd : HasFDerivAt T (R • ContinuousLinearMap.id ℝ E) z := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) x₀ z).add
        ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul R)
      rw [zero_add] at h1
      exact h1
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ (x₀ + R • z)) (x₀ + R • z) :=
      ((hφ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h_comp := hφ_at.comp z hT_fd
    rw [show ψ = φ ∘ T from rfl, h_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  have hgrad_eq : ∀ z : E, hwU.weakGrad z i = R * hw.weakGrad (x₀ + R • z) i := by
    intro z
    simp [hwU_def, MemW1pWitness.rescale_to_unitBall, smul_eq_mul]
  -- LHS of hUB_applied becomes:
  --   ∫ z in B₁, Φ(u(T z)) * R * (fderiv ℝ φ (T z))(single i 1)
  -- = R * ∫ z in B₁, Φ(u(T z)) * (fderiv ℝ φ (T z))(single i 1)
  -- = R * (R^d)⁻¹ * ∫ x in B_R, Φ(u x) * (fderiv ℝ φ x)(single i 1)    [by cov_helper]
  set c := (R ^ Module.finrank ℝ E)⁻¹ with hc_def
  have lhs_eq :
      ∫ z in Metric.ball (0 : E) 1, Φ (u (x₀ + R • z)) *
        (fderiv ℝ ψ z) (EuclideanSpace.single i 1) =
      R * (c * ∫ x in Metric.ball x₀ R,
        Φ (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    simp_rw [hfderiv_ψ, show ∀ z : E,
      Φ (u (x₀ + R • z)) * (R * (fderiv ℝ φ (x₀ + R • z)) (EuclideanSpace.single i 1)) =
        R * (Φ (u (x₀ + R • z)) * (fderiv ℝ φ (x₀ + R • z)) (EuclideanSpace.single i 1))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    exact cov_helper (fun x => Φ (u x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
  -- RHS of hUB_applied becomes:
  --   -∫ z in B₁, (Φ'(u(T z)) * R * hw.weakGrad(T z) i) * φ(T z)
  -- = -(R * (R^d)⁻¹ * ∫ x in B_R, (Φ'(u x) * hw.weakGrad x i) * φ x)
  -- (where we factor out R from the inner product using hgrad_eq)
  have rhs_eq :
      -∫ z in Metric.ball (0 : E) 1, (deriv Φ (u (x₀ + R • z)) *
        hwU.weakGrad z i) * ψ z =
      -(R * (c * ∫ x in Metric.ball x₀ R,
        (deriv Φ (u x) * hw.weakGrad x i) * φ x)) := by
    simp_rw [hgrad_eq, hψ_def, show ∀ z : E,
      (deriv Φ (u (x₀ + R • z)) * (R * hw.weakGrad (x₀ + R • z) i)) * φ (x₀ + R • z) =
        R * ((deriv Φ (u (x₀ + R • z)) * hw.weakGrad (x₀ + R • z) i) * φ (x₀ + R • z))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    congr 1
    exact cov_helper (fun x => (deriv Φ (u x) * hw.weakGrad x i) * φ x)
  -- From hUB_applied: lhs_eq.lhs = rhs_eq.lhs
  -- So: R * c * ∫ B_R Φ(u) * ∂ᵢφ = -(R * c * ∫ B_R (Φ'u · gi) · φ)
  -- Since R > 0 and c = (R^d)⁻¹ > 0, we can cancel R * c.
  rw [lhs_eq, rhs_eq] at hUB_applied
  have hRc_pos : 0 < R * c := by
    apply mul_pos hR
    simp only [hc_def]; positivity
  -- hUB_applied : R * (c * LHS) = -(R * (c * RHS))
  -- Cancel R * c > 0.
  nlinarith
omit [NeZero d] in
/-- The integrals in the weak derivative definition depend only on the values of the
integrand on `tsupport φ`. When `tsupport φ ⊆ Ω' ⊆ Ω`, the set-integral over Ω
equals the set-integral over Ω'. -/
private theorem setIntegral_eq_of_tsupport_subset
    {Ω Ω' : Set E} (hΩ'_sub : Ω' ⊆ Ω)
    {φ : E → ℝ} (hφ_supp : tsupport φ ⊆ Ω')
    {f : E → ℝ} :
    ∫ x in Ω, f x * φ x = ∫ x in Ω', f x * φ x := by
  have h1 : ∀ x, x ∉ Ω' → f x * φ x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))]
  have h2 : ∀ x, x ∉ Ω → f x * φ x = 0 :=
    fun x hx => h1 x (fun h => hx (hΩ'_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]
omit [NeZero d] in
private theorem setIntegral_fderiv_eq_of_tsupport_subset
    {Ω Ω' : Set E} (hΩ'_sub : Ω' ⊆ Ω)
    {φ : E → ℝ} (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Ω')
    {f : E → ℝ} (i : Fin d) :
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    ∫ x in Ω', f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
  have h1 : ∀ x, x ∉ Ω' → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    have hx_notin : x ∉ tsupport φ := fun h => hx (hφ_supp h)
    have hφ_eq : φ =ᶠ[𝓝 x] 0 :=
      (isClosed_tsupport (f := φ)).isOpen_compl.eventually_mem hx_notin |>.mono
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq hφ_eq]; simp
  have h2 : ∀ x, x ∉ Ω → f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 :=
    fun x hx => h1 x (fun h => hx (hΩ'_sub h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]
omit [NeZero d] in
set_option maxHeartbeats 3200000 in
/-- Local-to-global for `HasWeakPartialDeriv'`: if the property holds on every
ball `B(x, r) ⊆ Ω` (with `x ∈ Ω`), then it holds on `Ω`.

The proof uses a smooth partition of unity to decompose a test function `φ`
(with `tsupport φ ⊆ Ω`) into finitely many pieces, each supported in a ball
`B ⊆ Ω`. The IBP identity is applied to each piece on its ball, converted to `Ω`
(since the integrands vanish outside the ball), then summed. -/
private theorem HasWeakPartialDeriv'_of_local
    {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {g f : E → ℝ}
    (hf_loc : LocallyIntegrable f (volume.restrict Ω))
    (hg_loc : LocallyIntegrable g (volume.restrict Ω))
    (hloc : ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
      HasWeakPartialDeriv' (d := d) i g f (Metric.ball x₀ r)) :
    HasWeakPartialDeriv' (d := d) i g f Ω := by
  intro φ hφ hφ_cs hφ_supp
  set K := tsupport φ
  have hK_compact : IsCompact K := hφ_cs
  have hK_closed : IsClosed K := isClosed_tsupport φ
  -- For each x ∈ K ⊆ Ω, pick a ball in Ω
  have hR : ∀ (x : K), ∃ r, 0 < r ∧ Metric.ball (x : E) r ⊆ Ω := by
    intro ⟨x, hx⟩; exact Metric.isOpen_iff.mp hΩ x (hφ_supp hx)
  set U : K → Set E := fun x => Metric.ball (x : E) (hR x).choose
  have hU_pos : ∀ x : K, 0 < (hR x).choose := fun x => (hR x).choose_spec.1
  have hU_sub : ∀ x : K, U x ⊆ Ω := fun x => (hR x).choose_spec.2
  have hcover : K ⊆ ⋃ (x : K), U x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hU_pos ⟨x, hx⟩)⟩
  -- Smooth partition of unity subordinate to {U x}
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK_closed
    U (fun _ => isOpen_ball) hcover
  have hρ_fin_supp : ∀ x, (support (fun k => (ρ k : E → ℝ) x)).Finite :=
    fun x => ρ.locallyFinite.point_finite x
  have hρ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ρ k : E → ℝ) :=
    fun k => contMDiff_iff_contDiff.mp (ρ k).contMDiff
  -- ψ_k := ρ_k * φ is smooth, compactly supported, with tsupport ⊆ ball_k
  have hψ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun x => (ρ k : E → ℝ) x * φ x) :=
    fun k => (hρ_smooth k).mul hφ
  have hψ_tsupp_ρ : ∀ k, tsupport (fun x => (ρ k : E → ℝ) x * φ x) ⊆ tsupport (ρ k : E → ℝ) := by
    intro k; apply closure_minimal _ (isClosed_tsupport _)
    intro x hx; simp only [mem_support] at hx
    exact subset_tsupport _ (left_ne_zero_of_mul hx)
  have hψ_supp_ball : ∀ k, tsupport (fun x => (ρ k : E → ℝ) x * φ x) ⊆ U k :=
    fun k => (hψ_tsupp_ρ k).trans (hρ_sub k)
  have hψ_cs : ∀ k, HasCompactSupport (fun x => (ρ k : E → ℝ) x * φ x) := by
    intro k
    apply IsCompact.of_isClosed_subset hK_compact (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx; simp only [mem_support] at hx
    exact subset_tsupport φ (right_ne_zero_of_mul hx)
  -- φ = Σᶠ ρ_k · φ pointwise
  have hφ_sum : ∀ x, φ x = ∑ᶠ k, (ρ k : E → ℝ) x * φ x := by
    intro x
    by_cases hx : x ∈ K
    · conv_lhs => rw [show φ x = 1 * φ x from (one_mul _).symm, ← ρ.sum_eq_one hx]
      exact finsum_mul' (fun k => (ρ k : E → ℝ) x) (φ x) (hρ_fin_supp x)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- For each k: IBP on ball_k, converted to Ω
  have hIBP_Ω : ∀ k : K,
      ∫ x in Ω, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) =
        -∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x) := by
    intro k
    have hIBP_ball := hloc (k : E) (hU_sub k (Metric.mem_ball_self (hU_pos k)))
      (hR k).choose (hU_pos k) (hU_sub k)
      (fun x => (ρ k : E → ℝ) x * φ x) (hψ_smooth k) (hψ_cs k) (hψ_supp_ball k)
    rw [setIntegral_fderiv_eq_of_tsupport_subset (hU_sub k) (hψ_smooth k) (hψ_supp_ball k),
        setIntegral_eq_of_tsupport_subset (hU_sub k) (hψ_supp_ball k)]
    exact hIBP_ball
  -- Finite set S of active POU indices (those with support meeting K)
  have hS_fin : {k : K | (support (ρ k : E → ℝ) ∩ K).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hK_compact
  set S := hS_fin.toFinset
  -- φ = Σ_{k ∈ S} ρ_k * φ (finite sum)
  have hfinsum_eq_finset : ∀ x,
      ∑ᶠ k, (ρ k : E → ℝ) x * φ x = ∑ k ∈ S, (ρ k : E → ℝ) x * φ x := by
    intro x
    refine finsum_eq_sum_of_support_subset _ (fun k hk => ?_)
    rw [mem_support] at hk
    show k ∈ S; rw [Finite.mem_toFinset]; show (support (ρ k : E → ℝ) ∩ K).Nonempty
    by_cases hx : x ∈ K
    · exact ⟨x, mem_support.mpr (left_ne_zero_of_mul hk), hx⟩
    · exact absurd (image_eq_zero_of_notMem_tsupport hx) (right_ne_zero_of_mul hk)
  have hφ_finsum : ∀ x, φ x = ∑ k ∈ S, (ρ k : E → ℝ) x * φ x :=
    fun x => (hφ_sum x).trans (hfinsum_eq_finset x)
  -- Decompose g·φ and f·∂ᵢφ as finite sums
  have hgφ_sum : ∀ x, g x * φ x = ∑ k ∈ S, g x * ((ρ k : E → ℝ) x * φ x) := by
    intro x; conv_lhs => rw [hφ_finsum x]; rw [Finset.mul_sum]
  have hfun_eq : (fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x) =
      ∑ k ∈ S, (fun x => (ρ k : E → ℝ) x * φ x) := by
    ext x; simp [Finset.sum_apply]
  have hfderiv_sum : ∀ x,
      (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      ∑ k ∈ S, (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
    intro x
    have heq : φ = fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x := funext hφ_finsum
    have hfd_sum : fderiv ℝ (fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x) x =
        ∑ k ∈ S, fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x := by
      rw [hfun_eq]; exact fderiv_sum (fun k _ => (hψ_smooth k).differentiable (by simp) x)
    conv_lhs => rw [show φ = fun x => ∑ k ∈ S, (ρ k : E → ℝ) x * φ x from heq]
    rw [hfd_sum, ContinuousLinearMap.sum_apply]
  have hf_dφ_sum : ∀ x,
      f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      ∑ k ∈ S, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
    intro x; rw [hfderiv_sum x, Finset.mul_sum]
  -- Assembly: ∫_Ω f·∂ᵢφ = Σ_k ∫_Ω f·∂ᵢ(ρ_k·φ) = -Σ_k ∫_Ω g·(ρ_k·φ) = -∫_Ω g·φ
  calc ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x in Ω, ∑ k ∈ S, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
        congr 1; ext x; exact hf_dφ_sum x
    _ = ∑ k ∈ S, ∫ x in Ω, f x * (fderiv ℝ (fun x => (ρ k : E → ℝ) x * φ x) x) (EuclideanSpace.single i 1) := by
        rw [integral_finset_sum S (fun k _ => by
          let ψk : E → ℝ := fun x => (ρ k : E → ℝ) x * φ x
          have hψk_cont : Continuous (fun x =>
              (fderiv ℝ ψk x) (EuclideanSpace.single i 1)) :=
            ((hψ_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
          have hψk_cs : HasCompactSupport (fun x =>
              (fderiv ℝ ψk x) (EuclideanSpace.single i 1)) :=
            (hψ_cs k).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
          simpa [ψk, smul_eq_mul] using
            hf_loc.integrable_smul_right_of_hasCompactSupport hψk_cont hψk_cs)]
    _ = ∑ k ∈ S, -(∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x)) := by
        congr 1; ext k; exact hIBP_Ω k
    _ = -(∑ k ∈ S, ∫ x in Ω, g x * ((ρ k : E → ℝ) x * φ x)) :=
        by rw [Finset.sum_neg_distrib]
    _ = -(∫ x in Ω, ∑ k ∈ S, g x * ((ρ k : E → ℝ) x * φ x)) := by
        congr 1
        rw [integral_finset_sum S (fun k _ => by
          let ψk : E → ℝ := fun x => (ρ k : E → ℝ) x * φ x
          simpa [ψk, smul_eq_mul] using
            hg_loc.integrable_smul_right_of_hasCompactSupport
              (hψ_smooth k).continuous (hψ_cs k))]
    _ = -(∫ x in Ω, g x * φ x) := by
        congr 1; congr 1; ext x; exact (hgφ_sum x).symm
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 400000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {g : E → ℝ} {i : Fin d}
    (hwd : HasWeakPartialDeriv' (d := d) i g u Ω)
    (hu : MemW1p 2 u Ω)
    (hg_Lp : MemLp g 2 (volume.restrict Ω))
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    HasWeakPartialDeriv' (d := d) i (fun x => deriv Φ (u x) * g x) (fun x => Φ (u x)) Ω := by
  set hw := hu.toWitness with hw_def
  set gi := fun x => hw.weakGrad x i with gi_def
  have hgi_Lp : MemLp gi 2 (volume.restrict Ω) := hw.weakGrad_component_memLp i
  have hgi_weak : HasWeakPartialDeriv (d := d) i gi u Ω := hw.isWeakGrad i
  -- Both are weak i-derivatives of u, both in L²(Ω) ⊆ L^1_loc(Ω).
  have hg_ae : g =ᵐ[volume.restrict Ω] gi := by
    exact HasWeakPartialDeriv.ae_eq hΩ
      (show HasWeakPartialDeriv (d := d) i g u Ω by
        simpa [HasWeakPartialDeriv, HasWeakPartialDeriv'] using hwd)
      hgi_weak
      (hg_Lp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hgi_Lp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  suffices h : HasWeakPartialDeriv' (d := d) i
      (fun x => deriv Φ (u x) * gi x) (fun x => Φ (u x)) Ω by
    intro φ hφ hφ_cs hφ_supp
    have key := h φ hφ hφ_cs hφ_supp
    -- Replace gi by g in the RHS using g =ᵐ gi.
    convert key using 2
    -- Goal: ∫_Ω (Φ'(u) * g) * φ = ∫_Ω (Φ'(u) * gi) * φ
    -- Use integral_congr_ae on the restricted measure.
    apply integral_congr_ae
    -- Goal: ∀ᵐ x ∂(volume.restrict Ω), (Φ'(u x) * g x) * φ x = (Φ'(u x) * gi x) * φ x
    filter_upwards [hg_ae] with x hx
    rw [hx]
  obtain ⟨M, hM⟩ := hΦ'_bdd
  have hM_pos : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  -- Use HasWeakPartialDeriv'_of_local: prove on every ball, then extend to Ω.
  apply HasWeakPartialDeriv'_of_local hΩ
  · -- Φ ∘ u is locally integrable on Ω
    have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
      hw.memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hMu_loc : LocallyIntegrable (fun x => M * u x) (volume.restrict Ω) :=
      hu_loc.smul M
    have hΦ_lip : LipschitzWith ⟨M, hM_pos⟩ Φ :=
      lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
        change ‖deriv Φ t‖ ≤ M
        exact (Real.norm_eq_abs _).symm ▸ hM t)
    have hΦ_abs_le : ∀ t, |Φ t| ≤ M * |t| := by
      intro t
      have ht := hΦ_lip.dist_le_mul t 0
      simp [hΦ0, Real.norm_eq_abs] at ht
      exact ht
    exact hMu_loc.mono
      (hΦ.continuous.comp_aestronglyMeasurable hw.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_pos] using hΦ_abs_le (u x))
  · -- Φ'(u) · gi is locally integrable on Ω
    have hgi_loc : LocallyIntegrable gi (volume.restrict Ω) :=
      hgi_Lp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hMgi_loc : LocallyIntegrable (fun x => M * gi x) (volume.restrict Ω) :=
      hgi_loc.smul M
    exact hMgi_loc.mono
      (((hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable
        hw.memLp.aestronglyMeasurable).mul hgi_Lp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        calc
          ‖deriv Φ (u x) * gi x‖ = |deriv Φ (u x)| * |gi x| := by
            rw [Real.norm_eq_abs, abs_mul]
          _ ≤ M * |gi x| := mul_le_mul_of_nonneg_right (hM (u x)) (abs_nonneg _)
          _ = ‖M * gi x‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_pos])
  intro x₀ _hx₀ r hr hball
  -- On ball x₀ r ⊆ Ω, restrict the witness and apply sobolev_chain_rule_ball.
  let hw_ball := MemW1pWitness.restrict (d := d) isOpen_ball hball hw
  -- hw_ball.weakGrad = hw.weakGrad (same function, restricted domain)
  -- So hw_ball.weakGrad · i = gi
  -- Apply chain rule on the ball
  -- Apply chain rule on the ball.
  -- sobolev_chain_rule_ball gives:
  --   HasWeakPartialDeriv' i (fun x => deriv Φ (u x) * hw_ball.weakGrad x i) (Φ ∘ u) (ball x₀ r)
  -- Since hw_ball = MemW1pWitness.restrict isOpen_ball hball hw,
  -- hw_ball.weakGrad = hw.weakGrad, so hw_ball.weakGrad x i = gi x.
  -- We unfold to show the two functions are the same.
  exact sobolev_chain_rule_ball hr hw_ball (i := i) Φ hΦ hΦ0 ⟨M, hM⟩
end DeGiorgi
