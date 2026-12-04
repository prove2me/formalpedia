-- Prove2me | solution 1 for Formalism.L2.SG.Pf.psiTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:36:32.964971+00:00
-- url     : https://prove2.me/submissions/f1978c47-028e-4e4f-95ae-8e81368a8ae6

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Theorems.hex_6b.hex_d1.Thm_Formalism_L2_SG_Pf_Choice_frS_ne
import Theorems.hex_a5.hex_33.Thm_Formalism_L2_SG_Pf_Choice_rootSum_tr
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) : PsiTr C u τ := by
  intro m _
  unfold psiR psiS Formalism.QuantumDeterminants.psi
  set L := Formalism.QuantumDeterminants.ell D.R.k D.R.rS (zB X (C.Qi τ) u τ) m with hL
  have hsum : (frS D * L + star (frS D * L)) = ((2 * (D.host.ka / (2 * Real.pi)) * L.re : ℝ) : ℂ) := by
    unfold frS
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_add, Complex.add_conj]
    push_cast
    ring
  have hsplit : ∑ a, (rootCoord (X.B.I.ε (vOf X τ)) (fun a => rv X.B.I (vOf X τ) (X.eR a))
      (fun a => rv X.B.I (vOf X τ) (X.fR a)) (rv X.B.I (vOf X τ) (X.zR u)) (C.Q τ * m * C.Qi τ) a +
      star (rootCoord (X.B.I.ε (vOf X τ)) (fun a => rv X.B.I (vOf X τ) (X.eR a))
      (fun a => rv X.B.I (vOf X τ) (X.fR a)) (rv X.B.I (vOf X τ) (X.zR u)) (C.Q τ * m * C.Qi τ) a)) =
      frS D * L + star (frS D * L) := by
    rw [Finset.sum_add_distrib, ← star_sum, rootSum_tr X (frS_ne D) (C.isT τ) u m]
    rfl
  rw [hsplit, hsum, X.g_eq]
  congr 1
  have hg0 : ((D.host.g 0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D.host.g_prime 0).pos.ne'
  have hg1 : ((D.host.g 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (D.host.g_prime 1).pos.ne'
  have hre : (((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) * L).re =
      2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) * L.re := Complex.re_ofReal_mul _ _
  rw [hre]
  push_cast
  field_simp
end Formalism.L2.SG.Pf
