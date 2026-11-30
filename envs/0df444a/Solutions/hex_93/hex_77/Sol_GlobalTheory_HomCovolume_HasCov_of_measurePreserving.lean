-- Prove2me | solution 1 for GlobalTheory.HomCovolume.HasCov.of_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:58:47.250282+00:00
-- url     : https://prove2.me/submissions/da8f297b-56ff-453f-8882-8fbfc30ff65b

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
namespace GlobalTheory.HomCovolume
namespace HasCov
theorem _root_.solution {μ : Measure V} [μ.IsAddHaarMeasure] {ν : Measure W}
    [ν.IsAddHaarMeasure] (e : V ≃L[ℝ] W) (he : MeasurePreserving e μ ν) {L : Submodule ℤ V}
    {L' : Submodule ℤ W} (h : ∀ x, x ∈ L ↔ e x ∈ L') {c : ℝ} (hc : HasCov ν L' c) : HasCov μ L c := by
  obtain ⟨hd, hz, hcov⟩ := hc
  have hL : L = ZLattice.comap ℝ L' (e : V →ₗ[ℝ] W) := by
    ext x
    rw [h x]
    rfl
  subst hL
  exact ⟨ZLattice.comap_discreteTopology ℝ L' e.continuous e.injective, inferInstance,
    (ZLattice.covolume_comap L' ν μ he).trans hcov⟩
end HasCov
end GlobalTheory.HomCovolume
