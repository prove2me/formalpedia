-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreLiftRelDim_proof_3585c7fe50b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:56:34.995814+00:00
-- url     : https://prove2.me/submissions/bff00355-ad2e-4c1f-a56d-7c5576906b1b

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
import Theorems.hex_9c.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_segreLift_eba790414fcc
import Theorems.hex_24.hex_e5.Thm_GroundTheory_Arith_Abelian_Jacobian_exists_ringKrullDim_eq_trdeg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreLiftRelDim
theorem _root_.solution : SegreLiftRelDim.Statement := by
  intro F _ K _ _ ι _ W hW
  have := hW.isPrime
  have h := ringKrullDim_segreLift W hW.relevant
  obtain ⟨n, hA, -⟩ :=
    GroundTheory.Arith.Abelian.Jacobian.exists_ringKrullDim_eq_trdeg F (A := MRing ι F ⧸ W)
  unfold relDim
  erw [h, hA]
  rw [show ((n : WithBot ℕ∞) + 1) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) by norm_cast,
    show (n : WithBot ℕ∞) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) by norm_cast]
  simp only [WithBot.map_coe, Fintype.card_sum, Fintype.card_unit]
  congr 1
  change WithTop.map _ (WithTop.some (n + 1)) = WithTop.map _ (WithTop.some n)
  rw [WithTop.map_coe, WithTop.map_coe]
  congr 1
  push_cast
  ring
end SegreLiftRelDim
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
