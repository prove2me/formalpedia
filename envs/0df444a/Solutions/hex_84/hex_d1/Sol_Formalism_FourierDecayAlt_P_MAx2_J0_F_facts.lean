-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.F_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:40.250588+00:00
-- url     : https://prove2.me/submissions/89f9c3c2-361b-403c-bad1-be8e203f58b4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_31.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_actA_eq
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_69.hex_26.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_actA_eq
import Theorems.hex_0b.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_square_integrable_gamma_zeta_inv
import Theorems.hex_64.hex_e8.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_square_integrable_gamma_zetabar_inv
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_8b.hex_7f.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_mul_bdd
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (hτ : 0 ≤ (PP).TT) {δ : ℝ} {ψ : S (PP).TT}
    (hψ : Van δ ψ) (hψ1 : Van δ (th ψ)) (hψ2 : Van δ (thb ψ))
    {b : A PP (DQ PP)} (hb : MulMat δ b) {U : M.Ty PP → S (PP).TT}
    (hU : ∀ π, L2 (U π) ∧ L2 (z * U π) ∧ L2 (gg * (zi * th (U π))) ∧ L2 (gg * (zbi * thb (U π)))) (π : M.Ty PP) :
    (∀ q, GR q ≤ δ → ev (ψ * actA PP b U π) q = 0) ∧ L2 (ψ * actA PP b U π) ∧ L2 (z * (ψ * actA PP b U π)) ∧
      L2 (gg * (zi * th (ψ * actA PP b U π))) ∧ L2 (gg * (zbi * thb (ψ * actA PP b U π))) := by
  choose β hβg hβp using hb
  have hA : actA PP b U π = ∑ π', β π π' * U π' := by
    rw [actA_eq]; exact Finset.sum_congr rfl fun π' _ => hβp π π' (U π')
  rw [hA]
  obtain ⟨Cψ, hψv⟩ := hψ
  have hψ' : Van δ ψ := ⟨Cψ, hψv⟩
  refine ⟨fun q hq => by rw [ev_mul, (hψv q).1 hq, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact L2.sum _ _ fun π' _ => by rw [← mul_assoc]; exact (hψ'.mul_bdd (hβg π π').1).l2 (hU π').1
  · simp only [Finset.mul_sum]
    refine L2.sum _ _ fun π' _ => ?_
    have : z * (ψ * (β π π' * U π')) = (ψ * β π π') * (z * U π') := by ring
    rw [this]; exact (hψ'.mul_bdd (hβg π π').1).l2 (hU π').2.1
  · simp only [Finset.mul_sum, map_sum]
    refine L2.sum _ _ fun π' _ => ?_
    have : gg * (zi * th (ψ * (β π π' * U π'))) = (th ψ * β π π') * (gg * (zi * U π')) +
        (ψ * th (β π π')) * (gg * (zi * U π')) + (ψ * β π π') * (gg * (zi * th (U π'))) := by
      rw [th_mul, th_mul]; ring
    rw [this]
    have hz := L2.square_integrable_gamma_zeta_inv hτ (hU π').2.1
    exact (((hψ1.mul_bdd (hβg π π').1).l2 hz).add ((hψ'.mul_bdd (hβg π π').2.1).l2 hz)).add
      ((hψ'.mul_bdd (hβg π π').1).l2 (hU π').2.2.1)
  · simp only [Finset.mul_sum, map_sum]
    refine L2.sum _ _ fun π' _ => ?_
    have : gg * (zbi * thb (ψ * (β π π' * U π'))) = (thb ψ * β π π') * (gg * (zbi * U π')) +
        (ψ * thb (β π π')) * (gg * (zbi * U π')) + (ψ * β π π') * (gg * (zbi * thb (U π'))) := by
      rw [thb_mul, thb_mul]; ring
    rw [this]
    have hz := L2.square_integrable_gamma_zetabar_inv hτ (hU π').2.1
    exact (((hψ2.mul_bdd (hβg π π').1).l2 hz).add ((hψ'.mul_bdd (hβg π π').2.2).l2 hz)).add
      ((hψ'.mul_bdd (hβg π π').1).l2 (hU π').2.2.2)
end Formalism.FourierDecayAlt.P.MAx2.J0
