-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_nsmul_some_algEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:23:05.57721+00:00
-- url     : https://prove2.me/submissions/5b9b8dfb-c75c-4006-92c3-8d4328adf031

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
import Theorems.hex_e8.hex_17.Thm_GroundTheory_Global_Elliptic_baseChange_map_algEquiv
import Theorems.hex_23.hex_ce.Thm_GroundTheory_Global_Elliptic_nsmul_some_congr
import Theorems.hex_40.hex_d8.Thm_GroundTheory_Global_pointMapRing_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (ρ : ℂ ≃ₐ[F] ℂ) {m : ℕ} {x y : ℂ}
    (h : (A.baseChange ℂ).toAffine.Nonsingular x y)
    (hP : m • (Point.some x y h : (A.baseChange ℂ).toAffine.Point) = 0) :
    ∃ h' : (A.baseChange ℂ).toAffine.Nonsingular (ρ x) (ρ y),
      m • (Point.some (ρ x) (ρ y) h' : (A.baseChange ℂ).toAffine.Point) = 0 := by
  classical
  obtain ⟨h₁, e⟩ := pointMapRing_some (ρ : ℂ →+* ℂ) (A.baseChange ℂ) h
  have hA := baseChange_map_algEquiv A ρ
  have h₂ : (A.baseChange ℂ).toAffine.Nonsingular (ρ x) (ρ y) := by
    rw [← hA]
    exact h₁
  refine ⟨h₂, nsmul_some_congr hA h₁ h₂ ?_⟩
  have := congrArg (pointMapRing (ρ : ℂ →+* ℂ) (A.baseChange ℂ)) hP
  rwa [map_nsmul, e, map_zero] at this
end GroundTheory.Global.Elliptic
