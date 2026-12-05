-- Prove2me | solution 1 for PositivityTheory.ThKF0.frOK_skew
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:59.642459+00:00
-- url     : https://prove2.me/submissions/8d18df13-77eb-4f29-b7ed-ad7fffe4273d

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_20.hex_08.Thm_PositivityTheory_ThKF0_exists_frOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
theorem solution (hB : B.IsGood σ) {m m₁ i₀ i₁ r s : ℕ} {Y : Spc F E m} {Y₁ : Spc F E m₁} {H : Plane E m m₁}
    (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (hY : Y.IsSkew σ B r s) : ∃ Q, FrOK σ Y Y₁ H (-1) Q := by
  exact exists_frOK hB hH hY.lat rfl fun i j => by simp [hY.skew]
