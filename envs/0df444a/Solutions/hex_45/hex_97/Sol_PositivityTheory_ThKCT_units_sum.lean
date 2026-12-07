-- Prove2me | solution 1 for PositivityTheory.ThKCT.units_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:13:50.35264+00:00
-- url     : https://prove2.me/submissions/4351baf3-1ef8-4fed-bd0b-9ecc547c755e

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_4a.hex_86.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeLawAB
import Definitions.hex_d8.hex_c5.Def_Development_WeilBound_ThetaLifts_SmallCones_IsoActFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {K : Type} [Field K] {a : K → ℂ} (ha : Summable a) : ∑' ξ : Kˣ, a ξ = ∑' x, a x - a 0 := by
  classical
  have h1 : ∑' ξ : Kˣ, a ξ = ∑' x : {x : K // x ≠ 0}, a x :=
    (unitsEquivNeZero (G₀ := K)).tsum_eq (fun x : {x : K // x ≠ 0} => a x)
  have h2 : ∑' x : {x : K // x ≠ 0}, a x = ∑' x, (if x = 0 then 0 else a x) := by
    rw [show (∑' x : {x : K // x ≠ 0}, a x) = ∑' x : ({x : K | x ≠ 0} : Set K), a x from rfl, tsum_subtype]
    congr 1; ext x; by_cases hx : x = 0 <;> simp [hx, Set.indicator]
  rw [h1, h2, ha.tsum_eq_add_tsum_ite 0]
  ring
