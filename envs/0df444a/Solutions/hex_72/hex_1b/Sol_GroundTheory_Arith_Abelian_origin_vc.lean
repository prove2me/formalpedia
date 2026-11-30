-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.origin_vc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:59.964362+00:00
-- url     : https://prove2.me/submissions/ab630b01-ca75-453f-9440-a961a98b1d5f

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_fb.hex_c6.Thm_GroundTheory_Arith_Abelian_dvd_partials_of_singular
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {x₀ y₀ : 𝒪} (h : W.toAffine.Equation x₀ y₀)
    (hs : ¬(curveRed W).Nonsingular (residue 𝒪 x₀) (residue 𝒪 y₀)) :
    (((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₆ = 0 ∧
      π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₃ ∧
      π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₄) := by
  obtain ⟨hA, hB⟩ := dvd_partials_of_singular W hπ h hs
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [variableChange_a₃, variableChange_a₄, variableChange_a₆, inv_one, Units.val_one,
    one_pow, one_mul]
  refine ⟨by linear_combination -h, ?_, ?_⟩
  · convert hB using 1; ring
  · have := hA.neg_right
    convert this using 1; ring
end GroundTheory.Arith.Abelian
