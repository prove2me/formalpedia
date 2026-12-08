-- Prove2me | solution 1 for GlobalTheory.UnitTransl.modChar_of_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:22:46.241999+00:00
-- url     : https://prove2.me/submissions/5060143c-8fa9-43bb-a0f2-94332accf059

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_5c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarAdelicUpperUnitriangularEntryTranslateInvari
import Theorems.hex_38.hex_b3.Thm_GlobalTheory_UnitTransl_modChar_col
import Theorems.hex_8f.hex_19.Thm_GlobalTheory_UnitTransl_trunc_zero
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_UnitTransl_colPart_mem
import Theorems.hex_9d.hex_46.Thm_GlobalTheory_UnitTransl_colPart_col
import Theorems.hex_7d.hex_26.Thm_GlobalTheory_UnitTransl_trunc_succ
import Theorems.hex_db.hex_a0.Thm_GlobalTheory_UnitTransl_colPart_mul_trunc
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitTransl
variable {D : D7} {ρ : ℕ}
attribute [local instance] t2AE tagMx lcMx scMx t2Mx borelMx borelUX
attribute [local instance] lcSup
attribute [local instance] ccs
namespace GlobalTheory.UnitTransl
theorem _root_.solution {u : Mx D ρ ρ} (hu : u ∈ GlobalTheory.UnitU.uniSet D ρ) :
    ∀ k ≤ ρ, ∀ g : triGrp D ρ, (g : GL (Fin ρ) (AE D)).1 = trunc u k → modChar D ρ g = 1 := by
  intro k
  induction k with
  | zero =>
    intro _ g hg
    rw [trunc_zero] at hg
    have : g = 1 := Subtype.ext (Units.ext hg)
    rw [this, map_one]
  | succ k ih =>
    intro hk g hg
    have hk' : k < ρ := hk
    have hc := colPart_mem u k
    have hsq : colPart u k * colPart u k = 0 := sq_col hc (colPart_col u hk')
    let a : triGrp D ρ := ⟨colU (colPart u k) hsq, upper_one_add hc⟩
    have ha : modChar D ρ a = 1 := modChar_col hc (colPart_col u hk')
    have h2 : ((a⁻¹ * g : triGrp D ρ) : GL (Fin ρ) (AE D)).1 = trunc u k := by
      change (1 - colPart u k) * (g : GL (Fin ρ) (AE D)).1 = trunc u k
      rw [hg, trunc_succ hu]
      have e : trunc u k + colPart u k = (1 + colPart u k) * trunc u k := by
        rw [add_mul, one_mul, colPart_mul_trunc hu hk']
      rw [e, ← Matrix.mul_assoc, one_sub_mul_one_add hsq, Matrix.one_mul]
    have h3 := ih (Nat.le_of_succ_le hk) _ h2
    calc modChar D ρ g = modChar D ρ (a * (a⁻¹ * g)) := by rw [mul_inv_cancel_left]
      _ = 1 := by rw [map_mul, ha, h3, one_mul]
end GlobalTheory.UnitTransl
