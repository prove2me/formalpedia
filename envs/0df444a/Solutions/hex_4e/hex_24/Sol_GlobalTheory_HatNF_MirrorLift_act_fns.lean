-- Prove2me | solution 1 for GlobalTheory.HatNF.MirrorLift.act_fns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:57:44.974642+00:00
-- url     : https://prove2.me/submissions/e79cb4a4-6c16-4ed8-86b7-8296d97d7e72

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Theorems.hex_28.hex_48.Thm_GlobalTheory_HatNF_MirrorLift_dZ_eq
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_df.hex_3d.Thm_Formalism_FourierDecayAlt_P_TLB_act_c
import Theorems.hex_1e.hex_22.Thm_Formalism_FourierDecayAlt_P_TLB_act_ci
import Theorems.hex_57.hex_2c.Thm_Formalism_FourierDecayAlt_P_TLB_act_fn
import Theorems.hex_11.hex_bd.Thm_Formalism_FourierDecayAlt_P_TLB_mulAt_mul
import Theorems.hex_17.hex_e9.Thm_Formalism_FourierDecayAlt_P_TLB_mulAt_ofFn
import Theorems.hex_29.hex_7d.Thm_Formalism_FourierDecayAlt_P_big_cell_values
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
  {μ : Measure (Mt P.k P.r)} {L : LevelData (RA P Bs) P.r} {st : Start (RA P Bs)} {l0 : ℕ}
namespace GlobalTheory.HatNF.MirrorLift
theorem _root_.solution (hL : Q.IsActualLevel X L) {x : (Fin P.r → ℂ) × Q.Mx P.k P.r}
    (hx : x ∈ Q.DomR P.k P.r Bs.z Bs.z') :
    TLB.MulAt x L.Dr.1 (∏ a, x.1 a) ∧ TLB.MulAt x L.ζi.1 (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2)⁻¹ ∧
    TLB.MulAt x L.D.1 (dZ Bs.z Bs.z' (Q.wCell P.k P.r (Fin.last P.r) x.1 * x.2)) ∧
    TLB.MulAt x L.Di.1 (dZ Bs.z Bs.z' (Q.wCell P.k P.r (Fin.last P.r) x.1 * x.2))⁻¹ := by
  have hcell := big_cell_values P.k P.r Wp Wq Bs x hx
  have hDr : TLB.MulAt x L.Dr.1 (∏ a, x.1 a) := TLB.mulAt_ofFn L.c _ fun l => TLB.act_c X L hL x l
  have hDri : TLB.MulAt x L.Dri.1 (∏ a, (x.1 a)⁻¹) := TLB.mulAt_ofFn L.ci _ fun l => TLB.act_ci X L hL x l
  have hz : TLB.MulAt x L.ζ.1 (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2) := by
    rw [hL.2.2.2.2.2.2.1]; exact TLB.act_fn X x hx 0
  have hzi : TLB.MulAt x L.ζi.1 (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2)⁻¹ := by
    rw [hL.2.2.2.2.2.2.2.1]; exact TLB.act_fn X x hx 1
  refine ⟨hDr, hzi, ?_, ?_⟩
  · rw [dZ_eq, hcell.2.2.1]
    exact TLB.mulAt_mul hDr hz
  · rw [dZ_eq, hcell.2.2.1, mul_inv, ← Finset.prod_inv_distrib, mul_comm]
    exact TLB.mulAt_mul hzi hDri
end GlobalTheory.HatNF.MirrorLift
