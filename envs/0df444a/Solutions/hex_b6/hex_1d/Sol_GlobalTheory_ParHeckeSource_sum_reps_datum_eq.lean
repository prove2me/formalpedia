-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.sum_reps_datum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:29:38.577675+00:00
-- url     : https://prove2.me/submissions/012fe40c-e08e-4d8a-9951-6846b1bbe0dd

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_ParHeckeSource_val_dg
import Theorems.hex_47.hex_75.Thm_GlobalTheory_ParHeckeSource_mtor_eq_dg
import Theorems.hex_d9.hex_b4.Thm_GlobalTheory_ParHeckeSource_inv_torusElt_int
import Theorems.hex_fd.hex_c9.Thm_GlobalTheory_ParHeckeSource_card_filter_eq
import Theorems.hex_1a.hex_8d.Thm_GlobalTheory_ParHeckeSource_inSupp_mul_diag
import Theorems.hex_ac.hex_be.Thm_GlobalTheory_ParHeckeSource_unip_int
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_ParHeckeSource_term_eq
import Theorems.hex_79.hex_64.Thm_Formalism_FN_WDiv_term_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_DatumEigen_inSupp_mul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D D' : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (ξ : kˣ →* ℂˣ), IsTame ξ → ∀ (s : Finset D) (R : Finset (GL (A ⊕ D) k)) d, IsReps (mtor ϖ (-indic s)) R d → ∀ RK, IsRepsK (torusElt k D ϖ (-indic s)) RK → ∀ x : Matrix (A ⊕ D') (A ⊕ D) k, ∑ j ∈ R, ((ξ (GeneralLinearGroup.det j) * (ξ (d j))⁻¹ : ℂˣ) : ℂ) * datum ξ (x * (j * mtor ϖ (-indic s)).1) = ∑ g ∈ RK, liftS ξ (fun y => intInd (y * g.1)) x := by
  intro k _ _ _ _ A D D' _ _ _ _ _ _ ϖ hϖ ξ hξ s R d hR RK hRK x
  classical
  have hcard := card_filter_eq hϖ s hR hRK (u := x.toBlocks₁₁⁻¹ * x.toBlocks₁₂) (D' := D')
  rw [mtor_eq_dg] at hR hcard ⊢
  set T := torusElt k D ϖ (-indic s) with hTdef
  by_cases hx : InSupp x
  · have hL : ∀ j ∈ R, ((ξ (GeneralLinearGroup.det j) * (ξ (d j))⁻¹ : ℂˣ) : ℂ) * datum ξ (x * (j * dg A T).1) =
        if IsIntM (nmat (x.toBlocks₁₁⁻¹ * x.toBlocks₁₂) * j * dg A T).val.toBlocks₁₂ ∧
          IsIntM (schur x * (nmat (x.toBlocks₁₁⁻¹ * x.toBlocks₁₂) * j * dg A T).val.toBlocks₂₂)
        then datum ξ x else 0 := fun j hj => term_eq hξ hx (hR.1 j hj).1 (hR.1 j hj).2 T
    have hRt : ∀ g ∈ RK, liftS ξ (fun y => intInd (y * g.1)) x =
        if IsIntM (schur x * g.val) then datum ξ x else 0 := by
      intro g _
      simp only [liftS, intInd]
      by_cases h : ∀ i j, (schur x * g.val) i j ∈ 𝒪[k]
      · rw [if_pos h, if_pos (show IsIntM (schur x * g.val) from h), mul_one]
      · rw [if_neg h, if_neg (show ¬ IsIntM (schur x * g.val) from h), mul_zero]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hRt, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, hcard (unip_int hx) (schur x)]
  · have hL : ∀ j ∈ R, ((ξ (GeneralLinearGroup.det j) * (ξ (d j))⁻¹ : ℂˣ) : ℂ) * datum ξ (x * (j * dg A T).1) = 0 := by
      intro j hjR
      have hj := (hR.1 j hjR).1
      have hs : ¬ InSupp (x * (j * dg A T).val) := fun h => hx (by
        have h1 := inSupp_mul_diag h (inv_torusElt_int hϖ s)
        have e : x * (j * dg A T).val * (fromBlocks (1 : Matrix A A k) 0 0 (T⁻¹).val : Matrix (A ⊕ D) (A ⊕ D) k) =
            x * j.val := by
          rw [← val_dg (A := A), Matrix.mul_assoc, ← Units.val_mul, map_inv, mul_inv_cancel_right]
        rw [e] at h1
        have h2 := (GlobalTheory.DatumEigen.inSupp_mul h1 (inv_mem hj)).1
        rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h2)
      simp only [datum, dif_neg hs, mul_zero]
    rw [Finset.sum_eq_zero hL, Finset.sum_eq_zero]
    intro g _
    simp only [liftS, datum, dif_neg hx, zero_mul]
end GlobalTheory.ParHeckeSource
