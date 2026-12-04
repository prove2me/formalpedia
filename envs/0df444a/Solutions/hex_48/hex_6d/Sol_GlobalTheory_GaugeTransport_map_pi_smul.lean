-- Prove2me | solution 1 for GlobalTheory.GaugeTransport.map_pi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:45.678799+00:00
-- url     : https://prove2.me/submissions/82c01d74-858e-4b39-a627-8e326839505c

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_GaugeTransport_pi_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
namespace GlobalTheory.GaugeTransport
theorem _root_.solution {ι ι' : Type} [Fintype ι] [Fintype ι'] {α : ι → Type} {α' : ι' → Type}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (α' i)] (μ : ∀ i, Measure (α i))
    (μ' : ∀ i, Measure (α' i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (μ' i)] (c : ι → ℝ≥0) (c' : ι' → ℝ≥0)
    (τ : ι ≃ ι') (T : ∀ i, α' (τ i) ≃ᵐ α i) (hT : ∀ i, (c' (τ i) • μ' (τ i)).map (T i) = c i • μ i) :
    ∃ Φ : (∀ i, α' i) ≃ᵐ (∀ i, α i), (∀ g i, Φ g i = T i (g (τ i))) ∧
      ((∏ i, c' i) • Measure.pi μ').map Φ = (∏ i, c i) • Measure.pi μ := by
  refine ⟨(MeasurableEquiv.piCongrLeft α' τ).symm.trans (MeasurableEquiv.piCongrRight T), fun g i => rfl, ?_⟩
  rw [← pi_smul, ← pi_smul]
  have h1 := (measurePreserving_piCongrLeft (fun i => c' i • μ' i) τ).symm
  have h2 := measurePreserving_pi (fun i => c' (τ i) • μ' (τ i)) (fun i => c i • μ i)
    (f := fun i => T i) (fun i => ⟨(T i).measurable, hT i⟩)
  exact (h2.comp h1).map_eq
end GlobalTheory.GaugeTransport
