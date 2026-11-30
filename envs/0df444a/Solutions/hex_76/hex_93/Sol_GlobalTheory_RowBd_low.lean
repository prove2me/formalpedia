-- Prove2me | solution 1 for GlobalTheory.RowBd.low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:21:21.885569+00:00
-- url     : https://prove2.me/submissions/4cd7a522-c6b5-4f34-b095-323616b4f220

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstDiffStatement
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeRowDifferenceSummableBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.RowBd
namespace GlobalTheory.RowBd
theorem _root_.solution (τ : ℍ) (c d : ℤ) :
    min 1 τ.im * ‖shear ⌊τ.re⌋ (c, d)‖ ≤ 2 * ‖(c : ℂ) * τ + d‖ := by
  set m := min 1 τ.im
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmy : m ≤ τ.im := min_le_right _ _
  have hm0 : 0 < m := lt_min one_pos τ.im_pos
  set z : ℂ := (c : ℂ) * τ + d
  have hre : z.re = c * τ.re + d := by simp [z]
  have him : z.im = c * τ.im := by simp [z]
  have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hfl0 : (0:ℝ) ≤ τ.re - ⌊τ.re⌋ := by have := Int.floor_le τ.re; linarith
  have hfl1 : τ.re - ⌊τ.re⌋ < 1 := by have := Int.lt_floor_add_one τ.re; linarith
  have hc : m * |(c:ℝ)| ≤ ‖z‖ := by
    rw [him, abs_mul, abs_of_pos τ.im_pos] at h2
    nlinarith [abs_nonneg (c:ℝ)]
  have he : |((d + ⌊τ.re⌋ * c : ℤ) : ℝ)| ≤ |z.re| + |(c:ℝ)| := by
    have : ((d + ⌊τ.re⌋ * c : ℤ) : ℝ) = z.re - c * (τ.re - ⌊τ.re⌋) := by rw [hre]; push_cast; ring
    rw [this]
    have ha := abs_sub z.re (c * (τ.re - ⌊τ.re⌋))
    have hb : |(c:ℝ) * (τ.re - ⌊τ.re⌋)| ≤ |(c:ℝ)| := by
      rw [abs_mul, abs_of_nonneg hfl0]
      nlinarith [abs_nonneg (c:ℝ)]
    linarith
  simp only [shear, Equiv.coe_fn_mk, Prod.norm_def, Int.norm_eq_abs]
  rw [mul_max_of_nonneg _ _ hm0.le, max_le_iff]
  constructor
  · nlinarith [norm_nonneg z]
  · nlinarith [abs_nonneg (c:ℝ), abs_nonneg z.re]
end GlobalTheory.RowBd
