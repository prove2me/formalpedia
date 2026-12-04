-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.S_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:20:36.459063+00:00
-- url     : https://prove2.me/submissions/ea3d219c-89b0-4808-aa53-b1a6aeeb9481

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_68.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memF
import Theorems.hex_95.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memS
import Theorems.hex_77.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrb
import Theorems.hex_5b.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memD
import Theorems.hex_63.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDi
import Theorems.hex_b6.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDbi
import Theorems.hex_36.hex_99.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Drb_Dbi
import Theorems.hex_2a.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_ruleSSn
import Theorems.hex_03.hex_a9.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_S_eq
import Theorems.hex_69.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sw
import Theorems.hex_cf.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_shift_norm_commute_closure
import Theorems.hex_5a.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_raising_commute_D
import Theorems.hex_87.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_hat_commute_D_bar_inv
import Theorems.hex_08.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_raising_commute_D_bar_inv
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
variable (SS : A) (hf : ∀ x ∈ L.fns, x * SS = SS * x) (hp : ∀ l, L.p l * SS = SS * L.p l)
  (hpb : ∀ l, L.pb l * SS = SS * L.pb l) (hn : L.nab * SS = SS * L.nab - L.ζb * L.GGi * SS)
  (hns : L.nabs * SS = SS * L.nabs - L.ζ * L.GGi * SS)
include hf hp hpb hn hns
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (y : ℂ) : lb L y * (L.ζ * L.ζbi * SS) = (L.ζ * L.ζbi * SS) * lb L y +
    (algebraMap ℂ A L.TT * (L.ζbi * (L.ζ * L.ζbi * SS))) * la L y := by
  rw [S_eq L SS hf hp hpb hn hns]
  have e1 := ruleSSn L SS hf hp hpb hn hns (y + 1)
  rw [add_sub_cancel_right] at e1
  have fid : ∀ x : A, L.Dbi * (L.D * (algebraMap ℂ A L.TT * (L.Drb * (L.Di * (L.Dbi * x))))) =
      algebraMap ℂ A L.TT * (L.ζbi * (L.D * (L.Dbi * (L.Di * x)))) := by
    intro x
    have hz : (⟨L.Drb, memDrb L⟩ : Subring.closure (FS L)) * ⟨L.Dbi, memDbi L⟩ = ⟨L.ζbi, memF L (m_ζbi L)⟩ :=
      Subtype.ext (Drb_Dbi L)
    have h := congrArg Subtype.val (show (⟨L.Dbi, memDbi L⟩ : Subring.closure (FS L)) * ⟨L.D, memD L⟩ *
        (⟨algebraMap ℂ A L.TT, memS L _⟩ * (⟨L.Drb, memDrb L⟩ * ⟨L.Di, memDi L⟩)) * ⟨L.Dbi, memDbi L⟩ =
        ⟨algebraMap ℂ A L.TT, memS L _⟩ * ⟨L.ζbi, memF L (m_ζbi L)⟩ * (⟨L.D, memD L⟩ * ⟨L.Dbi, memDbi L⟩) *
          ⟨L.Di, memDi L⟩ by
      rw [← hz]; ring)
    simp only [Subring.coe_mul] at h
    have h2 := congrArg (· * x) h
    simp only [mul_assoc] at h2
    exact h2
  unfold la lb
  simp only [mul_assoc]
  rw [raising_commute_D, mul_add, raising_commute_D_bar_inv, e1.2, hat_commute_D_bar_inv, e1.1, fid, shift_norm_commute_closure L SS hf hp hpb hn hns (memDbi L),
    shift_norm_commute_closure L SS hf hp hpb hn hns (memDi L), sw L (memDbi L) (memD L)]
end Formalism.FourierDecayAlt.P.MAx3.NF
