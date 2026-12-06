-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.pure_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:11.697387+00:00
-- url     : https://prove2.me/submissions/93ef1510-adda-46e4-9bd8-e3f64b2a2000

import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_a0.hex_3c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ActsRhoFin
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_PureFactor_mulSupport_finite
import Theorems.hex_e1.hex_64.Thm_PI_VolStabS_AdmissibleCompactSupport_mulSupport_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (f : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ)
    (hstd : ∀ᶠ v in cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) (v : Pl F) (h : φ v = 0) : pure f φ = 0 := by
  funext x
  show f _ * ∏ᶠ u, _ = 0
  rw [finprod_eq_zero _ v (by rw [h]; rfl) (GlobalTheory.PureFactor.mulSupport_finite φ hstd x), mul_zero]
end PositivityTheory.ThKG.Loc.Cone
