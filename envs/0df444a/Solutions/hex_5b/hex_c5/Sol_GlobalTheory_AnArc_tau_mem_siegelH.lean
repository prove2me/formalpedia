-- Prove2me | solution 1 for GlobalTheory.AnArc.tau_mem_siegelH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:12:18.829334+00:00
-- url     : https://prove2.me/submissions/efcd985b-da82-4eb2-a3c3-272fa494f639

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_5d.hex_39.Thm_GlobalTheory_ThetaCompare_im_posDef_of_hermForm
import Theorems.hex_8f.hex_e0.Thm_GlobalTheory_AnArc_tau_isSymm
import Theorems.hex_9b.hex_ee.Thm_GlobalTheory_AnArc_HwMat_isHermitian
import Theorems.hex_11.hex_11.Thm_GlobalTheory_AnArc_Hw_pos
import Theorems.hex_e5.hex_4f.Thm_GlobalTheory_AnArc_hermForm_HwMat
import Theorems.hex_0c.hex_90.Thm_GlobalTheory_AnArc_im_Hw_Pw
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
variable {g : ℕ} {Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ)} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La} {S : Finset (Fin g)}
  {τ : ℂ → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.AnArc
theorem _root_.solution (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (hΦ : ∀ w u, Φ (A.Pw w (bas u)) = τ w *ᵥ ofIntVec (fun k => u (.inr k)) + ofIntVec (fun k => u (.inl k)))
    {w : ℂ} (hw : (A.BwMat w).PosDef) : τ w ∈ SiegelH (Fin g) := by
  have e1 : ∀ k, Φ (A.Pw w (bas (Pi.single (.inl k) 1))) = Pi.single k 1 := fun k => by
    rw [hΦ]; funext i; simp [ofIntVec, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ k, Φ (A.Pw w (bas (Pi.single (.inr k) 1))) = τ w *ᵥ Pi.single k 1 := fun k => by
    rw [hΦ]; funext i; simp [ofIntVec, mulVec, dotProduct, Pi.single_apply]
  refine ⟨tau_isSymm hEF hS hΦ w, im_posDef_of_hermForm (A.HwMat_isHermitian w Φ) (fun z hz => ?_)
    (fun j k => ?_) (fun j k => ?_)⟩
  · obtain ⟨v, rfl⟩ := Φ.surjective z
    rw [hermForm_HwMat]
    exact A.Hw_pos hw fun h => hz (by rw [h, map_zero])
  · rw [← e1 j, ← e1 k, hermForm_HwMat, A.im_Hw_Pw hw, hEF]
    simp [omegaStd]
  · rw [← e2 j, ← e1 k, hermForm_HwMat, A.im_Hw_Pw hw, hEF]
    simp [omegaStd, Pi.single_apply, eq_comm]
end GlobalTheory.AnArc
