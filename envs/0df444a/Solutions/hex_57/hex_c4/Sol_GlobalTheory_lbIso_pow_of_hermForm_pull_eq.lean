-- Prove2me | solution 1 for GlobalTheory.lbIso_pow_of_hermForm_pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:04.726832+00:00
-- url     : https://prove2.me/submissions/5e808550-7ed5-4989-9115-4bbe3eabb4cd

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Theorems.hex_7a.hex_a4.Thm_GlobalTheory_PullIso_val_resG
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_6b.hex_04.Thm_GlobalTheory_PullIso_exists_of_iSup
import Theorems.hex_39.hex_e3.Thm_GlobalTheory_PullIso_exists_of_local_quotient
import Theorems.hex_48.hex_d0.Thm_GlobalTheory_PullIso_pow_chart_iff
import Theorems.hex_5d.hex_46.Thm_GlobalTheory_PullIso_pull_chart_iff
import Theorems.hex_63.hex_6c.Thm_GlobalTheory_PullIso_val_pow_g
import Theorems.hex_85.hex_00.Thm_GlobalTheory_PullIso_val_pull_g
import Theorems.hex_2a.hex_1d.Thm_GlobalTheory_PullIso_lbIso_of_frames
import Theorems.hex_d5.hex_f7.Thm_GlobalTheory_PullIso_exists_generating_sections
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_09.hex_49.Thm_GlobalTheory_SymmetricSemicharacter_valueRules
import Theorems.hex_9e.hex_b1.Thm_GlobalTheory_isReduced_of_smooth_complex
import Theorems.hex_43.hex_93.Thm_GlobalTheory_semicharacter_sq_eq_one_of_symmetric
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory
open PullIso CubeValues SymmetricSemicharacter
namespace GlobalTheory
theorem _root_.solution :
    ∀ (P P' : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L P.g) (u' : HolUnif P'.A P'.L P'.g)
    (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u.Λ → ℂ) (Hm' : Matrix (Fin P'.g) (Fin P'.g) ℂ) (χ' : u'.Λ → ℂ),
  u.IsAH Hm χ → u'.IsAH Hm' χ' →
  (∀ (k : ℕ) θ, u.IsThetaFn Hm χ k θ → ∃! s, u.IsFnPow k s θ) →
  (∀ (k : ℕ) s, ∃! θ, u'.IsThetaFn Hm' χ' k θ ∧ u'.IsFnPow k s θ) →
  ∀ (F : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P'.g → ℂ)) (n : ℕ), (∀ l ∈ u.Λ, F l ∈ u'.Λ) →
  (∀ z w, hermForm Hm' (F z) (F w) = (n : ℂ) * hermForm Hm z w) → ∀ f : P.A ⟶ P'.A, (∀ z, u'.ex (F z) = u.ex z ≫ f) →
  ∃ N : ℕ, 1 ≤ N ∧ LBIso (lbPow (P'.L.pull f.left) N) (lbPow P.L (N * n)) := by
  intro P P' u u' Hm χ Hm' χ' hu hu' hsec hfn F n hΛ hH f hF
  obtain ⟨N, hN, m, s, hcov⟩ := exists_generating_sections P'
  have hFl : ∀ z, (u'.ex (F z)).left = (u.ex z).left ≫ f.left := fun z => by
    rw [hF, Over.comp_left]
  have hFd : Differentiable ℂ F := (LinearMap.toContinuousLinearMap F).differentiable
  choose θ hθ using fun i => (hfn N (s i)).exists
  have hθ0 : ∀ z, ∃ i, θ i z ≠ 0 := fun z => by
    obtain ⟨i, hi⟩ := exists_of_iSup (u'.ex z).left (fun i => Out.nonzeroLocus (s i))
      (by rw [hcov]; exact le_rfl)
    obtain ⟨k, hk⟩ := exists_of_iSup (u'.ex z).left _ hi
    have h1 := ((valueRules _ (u'.ex z).left).2.2.2.2.1 _ _).1 hk
    rw [(hθ i).2 k z fun y hy => P'.A.left.basicOpen_le _ (hk hy)] at h1
    exact ⟨i, left_ne_zero_of_mul h1⟩
  have hT : ∀ i, u.IsThetaFn Hm χ (2 * N * n) (fun z => θ i (F z) ^ 2) := fun i => by
    refine ⟨((hθ i).1.1.comp hFd).pow 2, fun l z => ?_⟩
    have h1 := (hθ i).1.2 ⟨F l, hΛ l l.2⟩ (F z)
    have c1 := semicharacter_sq_eq_one_of_symmetric P u Hm χ hu l
    have c2 := semicharacter_sq_eq_one_of_symmetric P' u' Hm' χ' hu' ⟨F l, hΛ l l.2⟩
    have e : Complex.exp (Real.pi * (n * hermForm Hm z l) + Real.pi / 2 * (n * hermForm Hm l l)) =
        Complex.exp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) ^ n := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp only [hH, e] at h1
    simp only [map_add, h1]
    generalize Complex.exp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) = a
    generalize χ' ⟨F l, hΛ l l.2⟩ = b at c2
    generalize χ l = c at c1
    have d1 : c ^ (2 * N * n) = 1 := by rw [_root_.mul_assoc, pow_mul, c1, one_pow]
    have d2 : b ^ (N * 2) = 1 := by rw [_root_.mul_comm, pow_mul, c2, one_pow]
    rw [mul_pow, mul_pow c, d1, ← pow_mul, mul_pow, d2]
    ring
  choose t ht using fun i => (hsec _ _ (hT i)).exists
  have hsm : Smooth P.A.hom := by
    have := P.smoothDim
    exact SmoothOfRelativeDimension.smooth P.g P.A.hom
  have : IsReduced P.A.left := isReduced_of_smooth_complex _ P.A.hom hsm
  have he : ∀ x : Sp ℂ ⟶ P.A.left, x ≫ P.A.hom = 𝟙 _ → ∃ z, (u.ex z).left = x := fun x hx => by
    obtain ⟨z, hz⟩ := u.ex_onto (Over.homMk x hx)
    exact ⟨z, congrArg (fun φ => φ.left) hz⟩
  have hK : ∀ (K : (lbPow (P'.L.pull f.left) (2 * N)).ι) z,
      ⊤ ≤ (u.ex z).left ⁻¹ᵁ (lbPow (P'.L.pull f.left) (2 * N)).U K →
      ⊤ ≤ (u'.ex (F z)).left ⁻¹ᵁ P'.L.U (K PUnit.unit PUnit.unit) := fun K z hz => by
    rw [hFl]
    exact (pull_chart_iff _ _ _ _).1 ((pow_chart_iff _ _ _ _).1 hz)
  refine ⟨2 * N, by omega, lbIso_of_frames P.A.hom (fun z => (u.ex z).left) he _ _
    (fun J z => u.fr (J PUnit.unit) z ^ (2 * N * n))
    (fun K z => u'.fr (K PUnit.unit PUnit.unit) (F z) ^ (2 * N))
    (fun J z hz => pow_ne_zero _ (u.fr_ne _ _ ((pow_chart_iff _ _ _ _).1 hz)))
    (fun K z hz => pow_ne_zero _ (u'.fr_ne _ _ (hK K z hz)))
    (fun J J' z hz hz' => ?_) (fun K K' z hz hz' => ?_) (fun J K => ?_)⟩
  · rw [val_pow_g _ _ _ _ _ hz hz', ← mul_pow, ← u.fr_compat _ _ _ ((le_preimage_inf _ _ _).2
      ⟨(pow_chart_iff _ _ _ _).1 hz, (pow_chart_iff _ _ _ _).1 hz'⟩)]
  · rw [val_pow_g _ _ _ _ _ hz hz', val_pull_g _ _ _ _ _ ((pow_chart_iff _ _ _ _).1 hz)
      ((pow_chart_iff _ _ _ _).1 hz'), ← hFl, ← mul_pow, ← u'.fr_compat _ _ _
      ((le_preimage_inf _ _ _).2 ⟨hK K z hz, hK K' z hz'⟩)]
  · have le : (lbPow P.L (2 * N * n)).U J ⊓ (lbPow (P'.L.pull f.left) (2 * N)).U K ≤
        f.left ⁻¹ᵁ (lbPow P'.L N).U (K PUnit.unit) := fun y hy =>
      Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (Set.mem_iInter.1 hy.2 PUnit.unit) PUnit.unit
    let σ := fun i => resG _ le ((f.left.app _).hom ((s i).f (K PUnit.unit)))
    have hσ : ∀ i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ ((lbPow P.L (2 * N * n)).U J ⊓
        (lbPow (P'.L.pull f.left) (2 * N)).U K) → valAt' (u.ex z).left _ (σ i * σ i) =
        θ i (F z) ^ 2 * u'.fr (K PUnit.unit PUnit.unit) (F z) ^ (2 * N) := fun i z hz => by
      have h1 : valAt' (u.ex z).left _ (σ i) =
          θ i (F z) * u'.fr (K PUnit.unit PUnit.unit) (F z) ^ N := by
        refine (val_resG _ le hz _).trans
          (((valueRules _ (u.ex z).left).2.2.2.1 _ f.left _ _).trans ?_)
        rw [← hFl]
        exact (hθ i).2 _ _ ((pow_chart_iff _ _ _ _).2 (hK K z ((le_preimage_inf _ _ _).1 hz).2))
      rw [val_mul _ hz, h1]
      ring
    refine exists_of_local_quotient P.A.hom (fun z => (u.ex z).left) he _ _
      (fun i => resG _ inf_le_left ((t i).f J)) (fun i => σ i * σ i) (fun z hz => ?_)
      (fun i z hz => ?_)
    · obtain ⟨i, hi⟩ := hθ0 (F z)
      refine ⟨i, ?_⟩
      rw [hσ i z hz]
      exact mul_ne_zero (pow_ne_zero _ hi)
        (pow_ne_zero _ (u'.fr_ne _ _ (hK K z ((le_preimage_inf _ _ _).1 hz).2)))
    · have n1 := u'.fr_ne _ _ (hK K z ((le_preimage_inf _ _ _).1 hz).2)
      rw [hσ i z hz, val_resG _ inf_le_left hz, ht i J z ((le_preimage_inf _ _ _).1 hz).1]
      field_simp
end GlobalTheory
