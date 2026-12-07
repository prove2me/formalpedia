-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BernBridge.Split.finSplit_of_narrow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:31.235617+00:00
-- url     : https://prove2.me/submissions/f84973d4-6538-447d-a1c0-2d74ff83ab68

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_bd.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinSplitOfNarrow
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_CompanionTheory_BernBridge_Split_indIrredLt_of
import Theorems.hex_c0.hex_4c.Thm_GlobalTheory_CompanionTheory_BernBridge_Split_unrMaps_of_lt
import Theorems.hex_f7.hex_2f.Thm_GlobalTheory_CompanionTheory_BernBridge_Split_finSplit_of_lt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ff.hex_b4.Thm_PositivityTheory_KCo_action_uniqueness
import Theorems.hex_5b.hex_30.Thm_PositivityTheory_ThK_SplitAsm_split_character_facts
import Theorems.hex_3a.hex_17.Thm_PositivityTheory_ThK_SplitAsm_valuation_integers_eq_completion
import Theorems.hex_f8.hex_7a.Thm_PositivityTheory_ThK_SplitDict_induced_vanish_of_vanish_on_integral
import Theorems.hex_a4.hex_58.Thm_PositivityTheory_ThK_SplitDict_split_place_dictionary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BernBridge GlobalTheory.CompanionTheory.BernBridge.Split
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitLoc.Unr
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] GlobalTheory.CompanionTheory.BernBridge.Split.measFv
attribute [local instance] GlobalTheory.CompanionTheory.BernBridge.Split.borelFv
namespace GlobalTheory.CompanionTheory.BernBridge.Split
theorem _root_.solution : (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a b : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ → IsUnitaryChar χ₂ →
    (a ≠ b ∨ χ₁ ≠ χ₂) → (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible) → PositivityTheory.ThK.FinSplit :=
  fun NB => finSplit_of_lt (unrMaps_of_lt (indIrredLt_of NB)) (indIrredLt_of NB) induced_vanish_of_vanish_on_integral split_place_dictionary
    PositivityTheory.KCo.action_uniqueness split_character_facts valuation_integers_eq_completion
end GlobalTheory.CompanionTheory.BernBridge.Split
