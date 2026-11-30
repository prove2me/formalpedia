-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:08.631896+00:00
-- url     : https://prove2.me/submissions/4056f681-a002-4b77-9ccf-3a36bcecd816

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Theorems.hex_c8.hex_92.Thm_GroundTheory_Arith_Abelian_star_point
import Theorems.hex_23.hex_d1.Thm_GroundTheory_Arith_Abelian_vc_star_step
import Theorems.hex_a9.hex_88.Thm_GroundTheory_Arith_Abelian_knBound_IVstar
import Theorems.hex_cb.hex_8e.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_IIIstar_IIstar
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc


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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ 2 * A₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : W.a₆ = π ^ 4 * A₆)
    (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W)) : KNBound K W 3 := by
  by_cases hex : ∃ x y Y : 𝒪, W.toAffine.Equation x y ∧ π ∣ x ∧ y = π ^ 2 * Y ∧ π ∣ 2 * Y + A₃
  · obtain ⟨x, y, Y, e, dx, rfl, hD⟩ := hex
    obtain ⟨-, Y', hY', hQ⟩ := star_point W hπ h1 h2 h3 h4 h6 e dx ⟨π * Y, by ring⟩
    have hYY : Y' = Y := mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) hY'.symm
    subst hYY
    obtain ⟨s1, s2, s3, s4, s6⟩ := vc_star_step W hπ h1 h2 h3 h4 h6 hQ hD
    refine (KNBound.of_vc K W ⟨1, 0, 0, π ^ 2 * Y'⟩ ?_).mono K (by norm_num : 2 ≤ 3)
    exact kodairaNeron_bound_IIIstar_IIstar K _ hπ s1 s2 s3 s4 s6 (hmin _)
  · push Not at hex
    exact knBound_IVstar K W hπ h1 h2 h3 h4 h6 fun x y Y e dx hy hD => hex x y Y e dx hy hD
end GroundTheory.Arith.Abelian
