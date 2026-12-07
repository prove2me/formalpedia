-- Prove2me | solution 1 for GlobalTheory.VacuumCharacter.vacChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:15.875511+00:00
-- url     : https://prove2.me/submissions/5fc2acf1-da27-47f1-88d5-2458aa7f6dd9

import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_1f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTraceStatement
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersRealPlaces
import Theorems.hex_b0.hex_fa.Thm_GlobalTheory_VacuumCharacter_torusVac_of_compactFock
import Theorems.hex_22.hex_2d.Thm_GlobalTheory_ChainFr_isVacF_of_isVacVec
import Theorems.hex_9c.hex_53.Thm_GlobalTheory_ChainFr_ptF_ofModel
import Theorems.hex_7f.hex_38.Thm_GlobalTheory_T_compact_subgroups_act_on_fock_vectors_all_signatures
import Theorems.hex_1c.hex_0f.Thm_GlobalTheory_T_lieAction_fockOperators_scalars_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open GlobalTheory GlobalTheory.VacuumCharacter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacuumCharacter
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.VacChar D := by
  intro D V W S S' M M' θ ψ χS χT ω f τ aS aT hθ hW hS hT hV
  have hF := GlobalTheory.ChainFr.isVacF_of_isVacVec hV
  have hK := GlobalTheory.T.compact_subgroups_act_on_fock_vectors_all_signatures D V W (GlobalTheory.ChainFr.Fr.ofModel M) (GlobalTheory.ChainFr.Fr.ofModel M') θ ψ χS χT ω f τ aS aT
    hθ hW hS hT hF hV.ne
  have hL := GlobalTheory.T.lieAction_fockOperators_scalars_trace D V W (GlobalTheory.ChainFr.Fr.ofModel M) (GlobalTheory.ChainFr.Fr.ofModel M') θ ψ χS χT ω f τ aS aT
    hθ hW hS hT hF
  have hC : CompactFock ψ θ M M' ω f τ aS aT := by
    obtain ⟨x, y, hx, hy, hk⟩ := hK
    refine ⟨x, y, hx, hy, fun g hg k hk' P => ?_⟩
    have e := hk g hg k hk' P
    rwa [GlobalTheory.ChainFr.ptF_ofModel] at e
  refine ⟨torusVac_of_compactFock ψ θ M M' ω f τ aS aT hC, hC, ?_, ?_⟩
  · intro X hX P z
    have e := hL.1 X hX P z
    rw [GlobalTheory.ChainFr.ptF_ofModel] at e
    rw [sub_eq_add_neg, ← neg_smul]
    exact e
  · intro Y hY P z
    have e := hL.2 Y hY P z
    rw [GlobalTheory.ChainFr.ptF_ofModel] at e
    exact e
end GlobalTheory.VacuumCharacter
