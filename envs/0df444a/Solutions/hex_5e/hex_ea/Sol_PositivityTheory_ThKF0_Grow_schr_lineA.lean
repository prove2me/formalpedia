-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.schr_lineA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:14.365412+00:00
-- url     : https://prove2.me/submissions/e2aa52eb-c9a7-4096-97bf-be0a63456b26

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_cc.hex_b9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSobA
import Definitions.hex_40.hex_85.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSobB
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_bc.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (a : V F κ) (t : ℝ) (Θ : (κ → AF F) → ℂ) (x : κ → AF F) :
    schr ψ (emb (t • ((a, 0) : V F κ × V F κ))) Θ x = Θ (x + lineA a t) := by
  have e : (emb (t • ((a, 0) : V F κ × V F κ))).2 = 0 := funext fun i => by
    change inf (t • (0 : mixedEmbedding.mixedSpace F)) = 0
    rw [smul_zero, inf, map_zero]
    rfl
  rw [schr, e, dotProduct_zero, dotProduct_zero, mul_zero, add_zero, AddChar.map_zero_eq_one, one_mul]
  rfl
end PositivityTheory.ThKF0.Grow
