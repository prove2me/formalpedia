-- Prove2me | solution 1 for Formalism.L2.Th1.D.CurveNormEndomorphisms.curveNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:00:36.119936+00:00
-- url     : https://prove2.me/submissions/200851a0-3d0c-49c2-9bbb-de1a2825e080

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_7f.hex_c9.Thm_Formalism_L2_Th1_C_curveEndoR
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_60.hex_5b.Thm_Formalism_L2_Th1_C_phNormFromDatum
import Theorems.hex_f8.hex_71.Thm_Formalism_L2_Th1_C_phOIsPh
import Theorems.hex_1d.hex_ac.Thm_Formalism_L2_Th1_C_simeqIffCong
import Theorems.hex_fa.hex_fc.Thm_Formalism_L2_Th1_D_EAux_intModel
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms
namespace Formalism.L2.Th1.D.CurveNormEndomorphisms
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (h2 : ‖(2 : K)‖ = 1) {g2 g3 : K} (s2 : K) (hg2 : ‖g2‖ ≤ 1) (hg3 : ‖g3‖ ≤ 1) {ι : Type}
    [Fintype ι] {neg : ι → ι} {xP yP : ι → K} {al albar : K}
    (hE : IsEndoCurve (shortW g2 g3) neg xP yP al) (hx : ∀ P, ‖xP P‖ ≤ 1) (hy : ∀ P, ‖yP P‖ ≤ 1)
    (hN : al * albar = (Fintype.card ι : K) + 1) (hal : ‖al‖ = 1)
    (hs : al * (al - albar) * s2 = ∑ P, xP P) :
    Simeq (PowerSeries.subst
        (Formalism.L2.Th1.C.mulBy (logSer (shortW g2 g3)) (expSer (shortW g2 g3)) al)
        (phCurve g2 g3 s2) : MvPowerSeries Unit K)
      (MvPowerSeries.C (al * albar) * phCurve g2 g3 s2) := by
  have hb2 : (shortW g2 g3).b₂ = 0 := (Formalism.L2.Th1.A.shortInv K g2 g3).1
  have hW := EAux.intModel hg2 hg3 h2
  have hC : Formalism.L2.Th1.C.CoeffIn (Formalism.G.unitBall K) (shortW g2 g3) := hW
  obtain ⟨hLP, hXW, hA, -, -⟩ := Formalism.L2.Th1.C.curveFrame K (Formalism.G.unitBall K) (shortW g2 g3) hC
  have hinv : ‖al⁻¹‖ ≤ 1 := by rw [norm_inv, hal, inv_one]
  have h2inv : ‖(2 : K)⁻¹‖ ≤ 1 := by rw [norm_inv, h2, inv_one]
  have hR := Formalism.L2.Th1.C.curveEndoR K (Formalism.G.unitBall K) (shortW g2 g3) hC ι neg xP yP al albar
    hE hx hy hN hal.le hinv (by rw [hb2]; simp)
  have hPh := (Formalism.L2.Th1.C.phOIsPh K (wpReg (shortW g2 g3)) (logSer (shortW g2 g3)) s2
    hLP.1 hLP.2.1).2
  have h := Formalism.L2.Th1.C.phNormFromDatum K (Formalism.G.unitBall K) (wpReg (shortW g2 g3)) s2
    (logSer (shortW g2 g3)) (expSer (shortW g2 g3)) _ (xS (shortW g2 g3)) _ ι neg xP _ _ al albar
    hLP hPh hXW hA h2inv hR (by rw [hs, hb2]; simp)
  have h' := (Formalism.L2.Th1.C.simeqIffCong K Unit _ _).2 h
  rw [MvPowerSeries.smul_eq_C_mul] at h'
  exact h'
end Formalism.L2.Th1.D.CurveNormEndomorphisms
