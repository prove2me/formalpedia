-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.htQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:55:00.319042+00:00
-- url     : https://prove2.me/submissions/b3643d26-7daf-4ad2-bc82-7abde100e22e

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_2c.hex_7f.Thm_GlobalTheory_Count_PerpStep_pre_eq
import Theorems.hex_1e.hex_58.Thm_Formalism_F_degQuot
import Theorems.hex_58.hex_98.Thm_Formalism_HN_Rerealization_covol_eq_exp
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) (N S : Submodule (𝓞 K) V) (hN : N.FG)
    (hS : IsSat (Formalism.HermitianLatticesTheory.realize b X) N S) :
    htQ b X N S = Real.exp (nd b X S - nd b X N) := by
  obtain ⟨l, r, -⟩ := plLat K V ι b X hX N hN
  obtain ⟨-, r', -⟩ := plLat K V ι b X hX S (Submodule.FG.of_le hN hS.1)
  obtain ⟨q1, -, q3⟩ := Formalism.F.degQuot _ _ _ l.2 hS.2
  unfold htQ nd
  rw [pre_eq, Rerealization.covol_eq_exp _ q1, ← Real.exp_add, r, r']
  congr 1
  unfold deg
  rw [q3]
  push_cast
  ring
end GlobalTheory.Count.PerpStep
