-- Prove2me | solution 1 for GlobalTheory.AutGrowth.SmoothFinite.fixed_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:38:41.364551+00:00
-- url     : https://prove2.me/submissions/9b1d4138-ad1e-4081-b8d0-5368e2569e60

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRep
import Definitions.hex_03.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreEnvelopingAlgebraCommuteRealLieSmoothingStatement
import Definitions.hex_2c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensityStatement
import Definitions.hex_cb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasingStatement
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMapsStatement
import Definitions.hex_0a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctionsStatement
import Definitions.hex_54.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingRightTranslateMaxCompactStatement
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalSpaceAutomorphicSmoothing
import Theorems.hex_35.hex_08.Thm_GlobalTheory_AutGrowth_SmoothFinite_spanK_induction
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_AutGrowth_SmoothFinite_fin_cpt_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth GlobalTheory.AutGrowth.SmoothFinite
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {φ : Sm E a}
namespace GlobalTheory.AutGrowth.SmoothFinite
theorem _root_.solution {k : GL (Fin a) (Af E)} (hk : k ∈ stabL φ) {w : Sm E a} (hw : w ∈ spanK E a φ) :
    finRep E a k w = w :=
  spanK_induction (p := fun w : Sm E a => finRep E a k w = w) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy])
    (fun c x hx => by rw [map_smul, hx])
    (fun c => by
      have hk' : finRep E a k φ = φ := hk
      rw [← Module.End.mul_apply, fin_cpt_comm, Module.End.mul_apply, hk']) hw
end GlobalTheory.AutGrowth.SmoothFinite
