-- Prove2me | solution 1 for GlobalTheory.ThFr.canFn_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:29.06617+00:00
-- url     : https://prove2.me/submissions/3facf101-2878-4294-8337-5bd3d525864f

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_f4.hex_75.Thm_GlobalTheory_ThFr_canFn_eq_canTh_mulVec
import Theorems.hex_29.hex_ae.Thm_GlobalTheory_ThFr_hMat_mulVec_perCx_real
import Theorems.hex_84.hex_f7.Thm_GlobalTheory_CanTh_canTh_translate
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_ThFr_hermForm_Hm
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
variable {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {x : Frame X.Ψ r}
variable (hs : IsSympl X bas) (hx : x ∈ X.dom)
include hs hx
namespace GlobalTheory.ThFr
theorem _root_.solution (a b : Fin g → ℝ) (u : Fin g ⊕ Fin g → ℝ) {y : Fin g → ℂ}
    (hy : y = perCx X bas idx x fun s => (u s : ℂ)) (z : Fin g → ℂ) :
    cexp (-(π * hermForm (Hm X bas idx x) z y) - π / 2 * hermForm (Hm X bas idx x) y y) *
        canFn X bas idx a b x (z + y) =
      translConst b (u ∘ Sum.inr) (u ∘ Sum.inl) *
        canFn X bas idx (a + u ∘ Sum.inr) (b + u ∘ Sum.inl) x z := by
  have hy' : hMat X bas idx x *ᵥ y = (fun i => ((u ∘ Sum.inl) i : ℂ)) +
      tauMat X bas idx x *ᵥ fun i => ((u ∘ Sum.inr) i : ℂ) := by
    rw [hy, hMat_mulVec_perCx_real idx hs hx]
    rfl
  rw [canFn_eq_canTh_mulVec, canFn_eq_canTh_mulVec, Matrix.mulVec_add, hermForm_Hm, hermForm_Hm, hy',
    ← GlobalTheory.CanTh.canTh_translate (tauMat_isSymm idx hs hx) (tauMat_im_posDef idx hs hx) a b
      (u ∘ Sum.inr) (u ∘ Sum.inl) rfl]
  rfl
end GlobalTheory.ThFr
