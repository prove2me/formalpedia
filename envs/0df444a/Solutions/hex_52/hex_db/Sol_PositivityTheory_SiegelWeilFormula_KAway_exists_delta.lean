-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:25.507593+00:00
-- url     : https://prove2.me/submissions/a611f075-daa2-4cc7-b946-f76624452f11

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBase
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Definitions.hex_68.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SigmaSigma
import Theorems.hex_e3.hex_15.Thm_P2M_PositivityTheory_SiegelWeilFormula_KAway_sigma_sigma__da27f75eff40
import Theorems.hex_a3.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_KAway_sigma_fix
import Theorems.hex_2a.hex_70.Thm_Formalism_FourierDecayAlt_P_S6x3_exists_delta
import Theorems.hex_43.hex_7d.Thm_Formalism_IndefR_Fin_U1_exists_delta
import Theorems.hex_6e.hex_8d.Thm_Formalism_L2_Col_GSD_exists_delta
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_dd.hex_a5.Thm_GlobalTheory_IdemSupport_exists_delta
import Theorems.hex_28.hex_7b.Thm_GlobalTheory_InfAdeleCM_exists_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution (hcm : IsCMExt F E σ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by
  obtain ⟨δ, h1, h2⟩ := Formalism.IndefR.Fin.U1.exists_delta σ (sigma_sigma' hcm) (sigma_fix hcm) hcm.2.2.1
  exact ⟨δ, h2, h1⟩
end PositivityTheory.SiegelWeilFormula.KAway
