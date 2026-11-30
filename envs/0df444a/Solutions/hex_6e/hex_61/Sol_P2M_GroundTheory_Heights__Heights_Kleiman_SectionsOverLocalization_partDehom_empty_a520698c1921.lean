-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_partDehom_empty_a520698c1921
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:49:38.463496+00:00
-- url     : https://prove2.me/submissions/7d6d0493-155e-466e-9798-89d5d243ded2

import Mathlib
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_3a.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocalRing
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_80.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ringKrullDim_eq_of_relDim_2d6e7bcb477f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim ringKrullDim_eq_of_relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution : partDehom (F := F) y c ∅ = mConeMapOver F y := by
  apply MvPolynomial.algHom_ext
  intro p
  simp [partDehom, mConeMapOver]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
