-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LinFlat.flatSection_linearAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:07:21.028115+00:00
-- url     : https://prove2.me/submissions/325bd84e-8bb7-4ad5-825b-ea3816bd98b6

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBoundStatement
import Definitions.hex_f6.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebra
import Theorems.hex_f0.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_star_hermForm
import Theorems.hex_4c.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_coef_unique
import Theorems.hex_ae.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_exists_rightInverse
import Theorems.hex_84.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_det_fromRows_ne_zero
import Theorems.hex_ff.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_det_fromRows_eq
import Theorems.hex_53.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_gram_expand
import Theorems.hex_4b.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_gram_posDef
import Theorems.hex_00.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LinFlat_reindexed
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LinFlat
open Matrix
open scoped ComplexOrder
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
namespace GlobalTheory.CompanionTheory.Ar.LinFlat
theorem _root_.solution : ∀ (p q g : ℕ) (T T' : (Fin g → ℂ) → (Fin g → ℂ)) (V : Fin p → Fin g → ℂ) (W : Fin q → Fin g → ℂ) (π : Fin p ⊕ Fin q → Fin g → ℂ) (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (Hm : Matrix (Fin g) (Fin g) ℂ), IsLinearMap ℂ T → Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) → S.det ≠ 0 → LinearIndependent ℂ V → LinearIndependent ℂ W → (∀ n, T (π n) ∈ Submodule.span ℂ (Set.range V)) → (∀ n, T' (π n) ∈ Submodule.span ℂ (Set.range W)) → (∀ m n, hermForm Hm (T (π m)) (T (π n)) - star (hermForm Hm (T' (π m)) (T' (π n))) = 2 * Complex.I * S m n) → ∃! x : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ × Matrix (Fin q) (Fin p ⊕ Fin q) ℂ × ℂ, (∀ n, T' (π n) = ∑ j, x.2.1 j n • W j) ∧ (∀ j n, ∑ m, x.1 j m * S m n = x.2.1 j n) ∧ x.2.2 ≠ 0 ∧ (∃ C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ, ∀ a, T (∑ m, C a m • π m) = V a) ∧ ∀ C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ, (∀ a, T (∑ m, C a m • π m) = V a) → (Matrix.fromRows C x.1).det = x.2.2 := by
  intro p q g T T' V W π S Hm hT hH hpos hS hV hW hTV hTW hrel
  choose a ha using fun n => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hTV n)
  choose b hb using fun n => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hTW n)
  let A : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ := Matrix.of fun i n => a n i
  let B : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.of fun j n => b n j
  have hA : ∀ n, ∑ i, A i n • V i = T (π n) := ha
  have hB : ∀ n, ∑ j, B j n • W j = T' (π n) := hb
  clear_value A B
  have hrel' : Aᵀ * (Matrix.of fun i j => HF Hm (V i) (V j)) * A.map star -
      (Bᵀ * (Matrix.of fun i j => HF Hm (W i) (W j)) * B.map star)ᵀ = (2 * Complex.I) • S := by
    ext m n
    rw [Matrix.sub_apply, Matrix.transpose_apply, gram_expand, gram_expand, hA, hA, hB, hB,
      ← star_hermForm hH (T' (π m)) (T' (π n)), hrel m n]
    simp
  obtain ⟨h0, hrA, hrG⟩ := reindexed A B S _ _ (gram_posDef Hm hH hpos V hV)
    (gram_posDef Hm hH hpos W hW) hS hrel'
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hSt : IsUnit (Sᵀ).det := by rwa [Matrix.det_transpose]
  let Fm : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ := ((Sᵀ)⁻¹ * Bᵀ)ᵀ
  have hAF : A * Fmᵀ = 0 := by simpa [Fm] using h0
  have hrF : Fm.rank = q := (Matrix.rank_transpose _).trans hrG
  have hFS : Fm * S = B := by
    have h1 : Sᵀ * ((Sᵀ)⁻¹ * Bᵀ) = Bᵀ := Matrix.mul_nonsing_inv_cancel_left _ _ hSt
    have h2 := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, Fm] using h2
  clear_value Fm
  have hexp : ∀ (C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ) (i : Fin p),
      T (∑ m, C i m • π m) = ∑ k, (A * Cᵀ) k i • V k := by
    intro C i
    have h1 : T (∑ m, C i m • π m) = ∑ m, C i m • T (π m) := by
      have := map_sum (hT.mk' T) (fun m => C i m • π m) Finset.univ
      simpa [hT.map_smul] using this
    rw [h1]
    simp_rw [← hA, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_comm]
  have hlift : ∀ C : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ,
      (∀ i, T (∑ m, C i m • π m) = V i) ↔ A * Cᵀ = 1 := by
    intro C
    constructor
    · intro h
      ext k i
      have := coef_unique hV (fun k => (A * Cᵀ) k i) (fun k => (1 : Matrix _ _ ℂ) k i)
        (by rw [← hexp, h]; simp [Matrix.one_apply])
      exact congrFun this k
    · intro h i
      rw [hexp, h]
      simp [Matrix.one_apply]
  obtain ⟨C₀, hC₀⟩ := exists_rightInverse A hrA
  refine ⟨(Fm, B, (fromRows C₀ Fm).det), ⟨?_, ?_, ?_, ⟨C₀, (hlift C₀).mpr hC₀⟩, ?_⟩, ?_⟩
  · intro n
    exact (hB n).symm
  · intro j n
    show ∑ m, Fm j m * S m n = B j n
    rw [← hFS, Matrix.mul_apply]
  · exact det_fromRows_ne_zero A C₀ Fm hAF hrF hC₀
  · intro C hC
    exact det_fromRows_eq A C₀ C Fm hAF hrF hC₀ ((hlift C).mp hC)
  · rintro ⟨F', B', d'⟩ ⟨h1, h2, -, -, h5⟩
    simp only at h1 h2 h5
    have hBB : B' = B := by
      ext j n
      have := coef_unique hW (fun j => B' j n) (fun j => B j n) (by rw [← h1 n, hB n])
      exact congrFun this j
    subst hBB
    have hFF : F' * S = Fm * S := by
      rw [hFS]
      ext j n
      rw [Matrix.mul_apply]
      exact h2 j n
    have hF' : F' = Fm := by
      have := congrArg (fun M => M * S⁻¹) hFF
      simpa [Matrix.mul_nonsing_inv_cancel_right _ _ hSu] using this
    subst hF'
    have hd := h5 C₀ ((hlift C₀).mpr hC₀)
    simp only [Prod.mk.injEq, true_and]
    exact hd.symm
end GlobalTheory.CompanionTheory.Ar.LinFlat
