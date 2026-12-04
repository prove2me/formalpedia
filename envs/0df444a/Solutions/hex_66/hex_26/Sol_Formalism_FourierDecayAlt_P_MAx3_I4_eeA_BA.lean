-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.eeA_BA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:28.73636+00:00
-- url     : https://prove2.me/submissions/6fe5555c-d73c-4854-ae53-4dcf74313e7b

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
import Theorems.hex_96.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_H_sc_memDG
import Theorems.hex_26.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_kap_comm_DG
import Theorems.hex_71.hex_f1.Thm_Formalism_FourierDecayAlt_P_MAx3_H_DrSC
import Theorems.hex_b2.hex_17.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_gen_BA
import Theorems.hex_61.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_kap_BA
import Theorems.hex_ab.hex_6f.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4___bi_eq_42bc98073f55
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (Y : ℂ) : eeA P (DQ P) Y ∈ BA L := by
  obtain ⟨-, -, -, -, -, -, hz, -, -, hzbi, -⟩ := id hL
  have hDrDG : L.Drb * L.Dri ∈ DG P := by
    obtain ⟨-, d2, d3, -⟩ := DrSC hL
    obtain ⟨w, hw⟩ := Subring.mul_mem _ d2 d3
    rw [← hw]; exact sc_memDG P w
  show zA P (DQ P) * zbiA P (DQ P) * _ ∈ BA L
  rw [← hz, ← hzbi, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hgen : L.Drb * L.Dri * SS P (DQ P) i ∈ bddSet P L :=
    Or.inl (Or.inr ⟨i, Set.mem_Icc.2 (Finset.mem_Icc.1 hi), rfl⟩)
  have hDD : L.D * L.Dbi ∈ bddSet P L := Or.inl (Or.inl (Or.inl (by simp)))
  have e1 : L.ζ * L.ζbi * (kap P (DQ P) (fun π => (Y + (M.rho P π i : ℂ))⁻¹) * SS P (DQ P) i) =
      L.D * L.Dbi * (kap P (DQ P) (fun π => (Y + (M.rho P π i : ℂ))⁻¹) * (L.Drb * L.Dri * SS P (DQ P) i)) := by
    rw [ζζbi_eq hL hLaw, mul_assoc (L.D * L.Dbi), ← mul_assoc (L.Drb * L.Dri),
      ← kap_comm_DG P _ hDrDG]
    simp only [mul_assoc]
  rw [e1]
  exact mul_mem (gen_BA hL hLaw hDD) (mul_mem (kap_BA hL hLaw _) (gen_BA hL hLaw hgen))
end Formalism.FourierDecayAlt.P.MAx3.I4
