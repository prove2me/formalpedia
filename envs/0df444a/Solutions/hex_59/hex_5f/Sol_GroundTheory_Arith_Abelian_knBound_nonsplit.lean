-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_nonsplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:17.496453+00:00
-- url     : https://prove2.me/submissions/545c2d8b-3aef-47d9-baf2-2608511eb3c1

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Theorems.hex_9d.hex_90.Thm_GroundTheory_Arith_Abelian_integralModel_map
import Theorems.hex_94.hex_f7.Thm_GroundTheory_Arith_Abelian_splitPoly_origin
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
import Theorems.hex_56.hex_50.Thm_GroundTheory_Arith_Abelian_knBound_of_no_tangent
import Theorems.hex_6c.hex_d9.Thm_GroundTheory_Arith_Abelian_knBound_one
import Theorems.hex_1e.hex_5a.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_iff
import Theorems.hex_72.hex_1b.Thm_GroundTheory_Arith_Abelian_origin_vc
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))]
    (hm : (W.map (algebraMap 𝒪 K)).HasMultiplicativeReduction 𝒪)
    (hns : ¬(W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪) : KNBound K W 2 := by
  by_cases hall : ∀ P, P ∈ E0Set K W
  · exact (knBound_one K W hall).mono K (by norm_num)
  push Not at hall
  obtain ⟨P, hP⟩ := hall
  obtain ⟨x₀, y₀, h₀, -, hs⟩ := (notMem_E0Set_iff K W P).1 hP
  have e₀ := equation_of_map K W h₀.1
  obtain ⟨h6, h3, h4⟩ := origin_vc W hπ e₀ hs
  refine KNBound.of_vc K W ⟨1, x₀, 0, y₀⟩ ?_
  refine knBound_of_no_tangent K _ hπ h3 h4 (by rw [h6]; exact dvd_zero _) fun s hs' => hns ?_
  refine { toHasMultiplicativeReduction := hm, splitMultiplicativeReduction := ?_ }
  rw [integralModel_map, splitPoly_origin W hπ h3 h4 (by rw [h6]; exact dvd_zero _)]
  set a := residue 𝒪 ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₁
  have hroot : residue 𝒪 s ^ 2 + a * residue 𝒪 s -
      residue 𝒪 ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₂ = 0 := by
    have := (dvd_iff_residue_eq_zero hπ).1 hs'
    simpa using this
  have hfac : X ^ 2 + C a * X - C (residue 𝒪 ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₂) =
      (X - C (residue 𝒪 s)) * (X - C (-residue 𝒪 s - a)) := by
    rw [show residue 𝒪 ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₂ =
      residue 𝒪 s ^ 2 + a * residue 𝒪 s by linear_combination -hroot]
    simp only [C_add, C_mul, C_pow, C_neg, C_sub]
    ring
  rw [hfac]
  exact (Splits.C _).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))
end GroundTheory.Arith.Abelian
