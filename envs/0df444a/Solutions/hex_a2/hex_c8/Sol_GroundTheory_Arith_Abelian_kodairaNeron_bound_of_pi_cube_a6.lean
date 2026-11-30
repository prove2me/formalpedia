-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.kodairaNeron_bound_of_pi_cube_a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:16:58.107434+00:00
-- url     : https://prove2.me/submissions/c4716c9f-b1f9-4281-8086-f1eb60d124fc

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Theorems.hex_8f.hex_60.Thm_GroundTheory_Arith_Abelian_notScalable_vc
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc
import Theorems.hex_98.hex_10.Thm_GroundTheory_Arith_Abelian_knBound_I0star
import Theorems.hex_e0.hex_a9.Thm_GroundTheory_Arith_Abelian_knBound_Istar
import Theorems.hex_8f.hex_fd.Thm_GroundTheory_Arith_Abelian_knBound_star
import Theorems.hex_80.hex_be.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_y_of_double_root
import Theorems.hex_f8.hex_e3.Thm_GroundTheory_Arith_Abelian_variableChange_raises_divisibility
import Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : W.Δ ≠ 0) (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆) :
    KNBound K W 4 := by
  by_cases hex : ∃ x y X : 𝒪, W.toAffine.Equation x y ∧ x = π * X ∧ π ∣ y ∧
      π ∣ 3 * X ^ 2 + 2 * A₂ * X + A₄
  · obtain ⟨x, y, X, e, rfl, dy, hD⟩ := hex
    have hP := (pi_sq_dvd_y_of_double_root W hπ h1 h2 h3 h4 h6 e rfl dy).2
    obtain ⟨s1, s2, s3, s4, s6⟩ := variableChange_raises_divisibility W hπ h1 h2 h3 h4 h6 hP hD
    refine KNBound.of_vc K W ⟨1, π * X, 0, 0⟩ ?_
    have hmin' := notScalable_vc hmin ⟨1, π * X, 0, 0⟩
    obtain ⟨B₃, hB₃⟩ := s3
    obtain ⟨B₆', hB₆'⟩ := s6
    by_cases hA : π ^ 2 ∣ ((⟨1, π * X, 0, 0⟩ : VariableChange 𝒪) • W).a₂
    · refine (knBound_star K _ hπ s1 hA hB₃ s4 hB₆' ?_).mono K (by norm_num)
      intro C'
      exact hmin' C'
    · obtain ⟨A₂', hA₂'⟩ := s2
      have hA₂'' : ¬π ∣ A₂' := by
        rintro ⟨c, rfl⟩; exact hA ⟨c, by rw [hA₂']; ring⟩
      exact knBound_Istar K _ hπ (by rwa [vc_Δ_one]) ⟨s1, ⟨A₂', hA₂', hA₂''⟩, ⟨B₃, hB₃⟩, s4,
        ⟨B₆', hB₆'⟩⟩
  · push Not at hex
    exact knBound_I0star K W hπ h1 h2 h3 h4 h6 fun x y X e hx hy hD => hex x y X e hx hy hD
end GroundTheory.Arith.Abelian
