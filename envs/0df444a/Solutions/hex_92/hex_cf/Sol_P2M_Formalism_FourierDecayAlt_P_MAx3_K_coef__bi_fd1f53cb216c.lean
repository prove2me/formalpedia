-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_MAx3_K_coef__bi_fd1f53cb216c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:01:13.373188+00:00
-- url     : https://prove2.me/submissions/50729c20-a2e8-4e47-985c-925ee1943bbb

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
import Theorems.hex_95.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memS
import Theorems.hex_ad.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDr
import Theorems.hex_77.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrb
import Theorems.hex_20.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDrbi
import Theorems.hex_9a.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memS
import Theorems.hex_a8.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDr
import Theorems.hex_42.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrb
import Theorems.hex_60.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDrbi
import Theorems.hex_d2.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem__d94a43a2c343
import Theorems.hex_da.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_i_21dbfdb81531
import Theorems.hex_03.hex_cd.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_b_a8f12abf5748
import Theorems.hex_bb.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_bi_3f357918d12e
import Theorems.hex_38.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memGG
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_27.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drb_Drbi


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.K
theorem _root_.solution : L.G * L.Dbi * L.Dbi = L.D * L.Dbi - algebraMap ℂ A L.TT * (L.ζi * L.ζbi * (L.D * L.Dbi)) := by
  have h1 : e L L.ζ (memζ L) * e L L.ζi (memζi L) = 1 := Subtype.ext L.ζ_ζi
  have h2 : e L L.ζb (memζb L) * e L L.ζbi (memζbi L) = 1 := Subtype.ext L.ζb_ζbi
  have h3 : e L L.Drb (memDrb L) * e L L.Drbi (memDrbi L) = 1 := Subtype.ext (Drb_Drbi L)
  have hG : e L L.GG (memGG L) = e L L.ζ (memζ L) * e L L.ζb (memζb L) - e L _ (memS L L.TT) :=
    Subtype.ext L.GG_def
  have key : e L L.Dr (memDr L) * e L L.Drb (memDrb L) * e L L.GG (memGG L) *
      (e L L.ζbi (memζbi L) * e L L.Drbi (memDrbi L)) * (e L L.ζbi (memζbi L) * e L L.Drbi (memDrbi L)) =
      e L L.Dr (memDr L) * e L L.ζ (memζ L) * (e L L.ζbi (memζbi L) * e L L.Drbi (memDrbi L)) -
      e L _ (memS L L.TT) * (e L L.ζi (memζi L) * e L L.ζbi (memζbi L) * (e L L.Dr (memDr L) * e L L.ζ (memζ L) *
        (e L L.ζbi (memζbi L) * e L L.Drbi (memDrbi L)))) := by
    rw [hG]
    linear_combination (e L L.Dr (memDr L) * e L L.ζ (memζ L) * e L L.ζbi (memζbi L) * e L L.Drbi (memDrbi L) *
        e L L.ζb (memζb L) * e L L.ζbi (memζbi L)) * h3 +
      (e L L.Dr (memDr L) * e L L.ζ (memζ L) * e L L.ζbi (memζbi L) * e L L.Drbi (memDrbi L)) * h2 -
      (e L _ (memS L L.TT) * e L L.Dr (memDr L) * e L L.ζbi (memζbi L) * e L L.ζbi (memζbi L) *
        e L L.Drbi (memDrbi L) * e L L.Drbi (memDrbi L) * e L L.Drb (memDrb L)) * 0 -
      (e L _ (memS L L.TT) * e L L.Dr (memDr L) * e L L.ζbi (memζbi L) * e L L.ζbi (memζbi L) *
        e L L.Drbi (memDrbi L)) * h3 +
      (e L _ (memS L L.TT) * e L L.ζbi (memζbi L) * e L L.Dr (memDr L) * e L L.ζbi (memζbi L) *
        e L L.Drbi (memDrbi L)) * h1
  have := congrArg Subtype.val key
  simpa [e, LevelData.G, LevelData.D, LevelData.Dbi, mul_assoc] using this
end Formalism.FourierDecayAlt.P.MAx3.K
