-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFock.fockMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:43.333609+00:00
-- url     : https://prove2.me/submissions/5c1b881f-0f32-4acd-8869-2a66f950f86c

import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f3.hex_65.Thm_PositivityTheory_SiegelWeilFormula_KFock_away_inv
import Theorems.hex_b4.hex_4d.Thm_PositivityTheory_SiegelWeilFormula_KFock_away_tens
import Theorems.hex_2e.hex_3b.Thm_PositivityTheory_SiegelWeilFormula_KFock_fock_dec
import Theorems.hex_b6.hex_17.Thm_PositivityTheory_SiegelWeilFormula_KFock_fock_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFock
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KFock
theorem _root_.solution : FockMem := by
  intro F E _ _ _ _ _ σ d R
  exact ⟨fock_le d R, fun w Ψ hΨ => ⟨fun P => away_tens R w Ψ hΨ P, away_inv R w Ψ hΨ⟩, fun w f hf => fock_dec R w f hf⟩
end PositivityTheory.SiegelWeilFormula.KFock
