-- Prove2me | solution 1 for Formalism.L2.SG.Pf.choiceExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:01:48.054677+00:00
-- url     : https://prove2.me/submissions/248eea07-94f2-4ef4-9861-fe05d5921b42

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
import Theorems.hex_a0.hex_7a.Thm_Formalism_L2_SG_Pf_Choice_isHaarOn_muS
import Theorems.hex_bc.hex_10.Thm_Formalism_L2_SG_Pf_Choice_haar_tr
import Theorems.hex_d2.hex_34.Thm_Formalism_L2_SG_Pf_Choice_y_exists
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958
import Theorems.hex_28.hex_bf.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_zero
import Theorems.hex_a8.hex_6e.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_top
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_e1.hex_06.Thm_Formalism_L2_SG_Pf_Choice_transpC_exists
import Theorems.hex_6a.hex_74.Thm_Formalism_L2_SG_Pf_Choice_zTr_of
import Theorems.hex_9d.hex_4d.Thm_Formalism_L2_SG_Pf_QuotMeasExists_quotMeasExists
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_8a.hex_4f.Thm_Formalism_MainNotions_S_Inh_haar_probability_compact_subgroup
import Theorems.hex_3c.hex_30.Thm_Formalism_MainNotions_S_Inh_obj_cayleyU_rows
import Theorems.hex_c6.hex_83.Thm_Formalism_MainNotions_S_Inh_one_mem_unitary_stabilizer_set
import Theorems.hex_a5.hex_fe.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_inv_mem
import Theorems.hex_84.hex_d7.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_mul_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact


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
theorem _root_.solution {D : D7} (X : HidaSetting D) [Nonempty D.what₂.Word] (θ : ℝ) : ChoiceExists X θ := by
  intro hθ
  classical
  choose Q Qi hQ using transpC_exists X (Classical.arbitrary D.what₂.Word)
  have hy : ∀ τ, ∃ y, y ∈ UH (Hpk D.R.k D.R.rS) ∧ ∃ P, IsCayleyU D.R.k D.R.rS (epsSH D.R) P ∧
      sigB X (Q τ) (Qi τ) τ y (X.B.w (vOf X τ)) ∈ lowKSub (epsSH D.R) (lamD D τ)
        (fun g => sigB X (Q τ) (Qi τ) τ (P⁻¹ * g * P)) := by
    intro τ
    obtain ⟨P, hP⟩ := Formalism.MainNotions.S.Inh.obj_cayleyU_rows D
    obtain ⟨h1, h2, hg, -⟩ := hQ τ
    obtain ⟨y, hyU, hyl⟩ := y_exists (n_eq' X) (X.B.I.ε (vOf X τ)) (epsSH D.R)
      (fun i => by rw [X.eps_eq]; exact congrArg (epsS D.R) (Fin.ext rfl))
      (X.B.lam (vOf X τ)) (lamD D τ)
      (fun i => by
        rw [X.lam_eq, show X.pl (vOf X τ) = τ from X.pl.apply_symm_apply τ]
        exact congrArg (lamS D.R (D.hc τ)) (Fin.ext rfl))
      (X.B.σ (vOf X τ)) (X.ds (vOf X τ)).2.2.1 (X.low (vOf X τ)).2 (Q τ) (Qi τ) h2 hg P hP
    exact ⟨y, hyU, P, hP, hyl⟩
  choose y hyU hyl using hy
  have hZ : ∀ u τ, inWb D.R.k D.R.rS (zB X (Qi τ) u τ) ∧ 0 < Tz D.R.k D.R.rS (zB X (Qi τ) u τ) := fun u τ => by
    obtain ⟨hz, hT⟩ := zTr_of X (hQ τ) u
    exact ⟨hz, hT ▸ Tr_pos D u⟩
  have hW : ∀ u τ, ∃ μ : MeasureTheory.Measure (Mt D.R.k D.R.rS),
      Formalism.MainNotions.S.IsHaarOn (UWset D.R.k D.R.rS (zB X (Qi τ) u τ)) μ ∧ μ Set.univ = 1 := fun u τ =>
    Formalism.MainNotions.S.Inh.haar_probability_compact_subgroup _ (Formalism.MainNotions.S.Inh.one_mem_unitary_stabilizer_set _) (Formalism.MainNotions.S.Inh.unitary_stabilizer_mul_mem _)
      (fun a => Hpk D.R.k D.R.rS * aᴴ * Hpk D.R.k D.R.rS)
      ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const)
      (fun a ha => Formalism.MainNotions.S.Inh.unitary_stabilizer_inv_mem _ a ha)
      (PI.QuotSetU.UnitaryGroupMassFormula.unitary_weyl_compact _ _ _ (hZ u τ).1 (hZ u τ).2)
  choose muW hWh hW1 using hW
  have hN : ∀ u τ, ∃ ν, Formalism.MainNotions.S.IsQuotMeas (muGB X (Q τ) (Qi τ) τ) (Formalism.MainNotions.S.muS (muW u τ) (muNB D θ)) ν := by
    intro u τ
    obtain ⟨h1, h2, hg, -⟩ := hQ τ
    exact Formalism.L2.SG.Pf.QuotMeasExists.quotMeasExists _ _ _ (hZ u τ).1 (hZ u τ).2 _ _
      (haar_tr (n_eq' X) _ _ _ h2 hg)
      (isHaarOn_muS (hZ u τ).1 (hZ u τ).2 (hWh u τ) (hW1 u τ) (kapN_ne_zero D hθ) (kapN_ne_top D θ))
  choose nuS hnuS using hN
  exact ⟨Choice.mk Q Qi hQ y hyU hyl muW hWh hW1 nuS hnuS⟩
end Formalism.L2.SG.Pf
