-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg.minor_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:42:35.889846+00:00
-- url     : https://prove2.me/submissions/e21b4e88-e9f9-4c52-bab0-f821b28fc3bb

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_03.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeRegularEntries
import Theorems.hex_cb.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_stepCols_ne_empty
import Theorems.hex_e6.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_coord_ne
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_coord_ne
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_c4.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_detFac_ne_zero
import Theorems.hex_63.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_minor_unitCols
import Theorems.hex_10.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_stepRows_same_side
import Theorems.hex_14.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_unitCols_blockDiag
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_27.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_PB_UnitComb_stepCols_ne_empty
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FrameChange
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
  {zb : (Σ k, baseIdx ι M.blk k) → ℂ} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg
theorem _root_.solution (hz : zb ∈ mcPts (mCoordIdeal M.x)) (hF₁ : M.IsFrame F₁) (hF₂ : M.IsFrame F₂)
    (hG₁ : M.GoodAt F₁ (mCoordIdeal zb)) (hG₂ : M.GoodAt F₂ (mCoordIdeal zb)) (p : Ψ × Fin N) (k : K)
    (hp : M.blk p = some k) {I₀ I' : Finset (Fin N)} (hI₀ : IsStepRows N j p.2 I₀)
    (hI' : IsStepRows N j p.2 I') :
    minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I₀ I' =
      (detFac j p.2 ((F₁.T p.1)⁻¹ * F₂.T p.1))⁻¹ *
        ((∏ k', M.x ⟨k', F₂.c k'⟩ ^ M.b p k') / ∏ k', M.x ⟨k', F₁.c k'⟩ ^ M.b p k') *
        ∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * F₂.u ⟨k, m⟩ I' := by
  have hj := M.j_le
  have hT₁ := hF₁.1 p.1
  have hT₂ := hF₂.1 p.1
  have hu₁ : IsUnit (F₁.T p.1).det := hT₁.2.isUnit
  have hi := GlobalTheory.T.block_diagonal_minor_vanishing M.Ω N j p.2 hj
  have hC : IsBlockDiag j ((F₁.T p.1)⁻¹ * F₂.T p.1) := (hT₁.1.inv hu₁).mul hT₂.1
  have hdet : ((F₁.T p.1)⁻¹ * F₂.T p.1).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact mul_ne_zero (by simpa using hT₁.2) hT₂.2
  have hD := detFac_ne_zero hj p.2 hC hdet
  have hd₁ := detFac_ne_zero hj p.2 hT₁.1 hT₁.2
  have hm := (hi.2.2.2 _ _ hT₁.1 hC).2
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu₁] at hm
  have hA₁ : (∏ k', M.x ⟨k', F₁.c k'⟩ ^ M.b p k') ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k' _ => zpow_ne_zero _ (coord_ne hz (hG₁.1 k'))
  have hE : IsBlockDiag j (unitCols I' (stepCols N j p.2) hI'.1 : Matrix (Fin N) (Fin N) M.Ω) :=
    unitCols_blockDiag _ _ _ (stepRows_same_side hI')
  have hmin : ∀ I, minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1 * unitCols I' (stepCols N j p.2) hI'.1) I (stepCols N j p.2) =
      minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I' := fun I => by
    rw [hi.1]
    simp only [minor_unitCols, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : ∀ m : ι k, ∑ I, F₂.u ⟨k, m⟩ I * minorIJ (unitCols I' (stepCols N j p.2) hI'.1) I (stepCols N j p.2) =
      F₂.u ⟨k, m⟩ I' := fun m => by
    simp only [minor_unitCols, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

  have rel : ∀ m : ι k, detFac j p.2 (F₂.T p.1) * (∏ k', M.x ⟨k', F₁.c k'⟩ ^ M.b p k') *
      ∑ I, F₁.u ⟨k, m⟩ I * minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I' =
      detFac j p.2 (F₁.T p.1) * (∏ k', M.x ⟨k', F₂.c k'⟩ ^ M.b p k') * F₂.u ⟨k, m⟩ I' := fun m => by
    have e1 := hF₁.2.1 p k hp m _ (hC.mul hE)
    have e2 := hF₂.2.1 p k hp m _ hE
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu₁] at e1
    simp only [hmin] at e1
    rw [hr m] at e2
    linear_combination (-detFac j p.2 (F₂.T p.1)) * e1 + detFac j p.2 (F₁.T p.1) * e2

  have hread : ∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * ∑ I, F₁.u ⟨k, m⟩ I * minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I' =
      minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I₀ I' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ I, ∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * (F₁.u ⟨k, m⟩ I * minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I') =
        if I₀ = I then minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I' else 0 := fun I => by
      by_cases hI : IsStepRows N j p.2 I
      · have e := hF₁.2.2.1 p k hp I₀ I hI₀ hI
        calc _ = (∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * F₁.u ⟨k, m⟩ I) * minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I' := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
          _ = _ := by rw [e]; split_ifs <;> simp
      · have h0 : minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I I' = 0 := by
          rw [← hmin I]
          exact (hi.2.1 _ I (hC.mul hE) hI).resolve_right (stepCols_ne_empty p.2)
        simp [h0]
    simp only [this]
    simp
  have hsum : detFac j p.2 (F₂.T p.1) * (∏ k', M.x ⟨k', F₁.c k'⟩ ^ M.b p k') *
      minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I₀ I' =
      detFac j p.2 (F₁.T p.1) * (∏ k', M.x ⟨k', F₂.c k'⟩ ^ M.b p k') *
        ∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * F₂.u ⟨k, m⟩ I' := by
    rw [← hread, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination F₁.u' I₀ ⟨k, m⟩ * rel m
  rw [hm] at hsum
  generalize detFac j p.2 ((F₁.T p.1)⁻¹ * F₂.T p.1) = D at *
  generalize detFac j p.2 (F₁.T p.1) = d₁ at *
  generalize (∏ k', M.x ⟨k', F₁.c k'⟩ ^ M.b p k') = A₁ at *
  field_simp
  have h2 : d₁ * (D * A₁ * minorIJ ((F₁.T p.1)⁻¹ * F₂.T p.1) I₀ I') =
      d₁ * ((∏ k', M.x ⟨k', F₂.c k'⟩ ^ M.b p k') * ∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * F₂.u ⟨k, m⟩ I') := by
    linear_combination hsum
  have h3 := mul_left_cancel₀ hd₁ h2
  linear_combination h3
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg
