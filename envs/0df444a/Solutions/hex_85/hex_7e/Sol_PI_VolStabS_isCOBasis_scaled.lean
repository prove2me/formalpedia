-- Prove2me | solution 1 for PI.VolStabS.isCOBasis_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:32:40.767128+00:00
-- url     : https://prove2.me/submissions/00db2e5d-45f1-4ffd-b7eb-3639662c7722

import Mathlib
import Definitions.hex_2b.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSt
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_80.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVNA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Topology Filter
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution {𝕜 V : Type} [Field 𝕜] [TopologicalSpace 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [ContinuousSMul 𝕜 V] (L : AddSubgroup V)
    (hLo : IsOpen (L : Set V)) (hLc : IsCompact (L : Set V)) (π : 𝕜) (h0 : π ≠ 0)
    (hπ : Tendsto (fun k : ℕ => π ^ k) atTop (𝓝 0)) : IsCOBasis (scaledB 𝕜 L) := by
  intro N hN
  have hev : ∀ᶠ c in 𝓝 (0 : 𝕜), ∀ y ∈ (L : Set V), c • y ∈ N := by
    apply hLc.eventually_forall_of_forall_eventually
    intro y _
    have hc : Tendsto (fun p : 𝕜 × V => p.1 • p.2) (𝓝 ((0 : 𝕜), y)) (𝓝 ((0 : 𝕜) • y)) :=
      continuous_smul.tendsto _
    rw [zero_smul] at hc
    exact hc hN
  obtain ⟨k, hk⟩ := (hπ.eventually hev).exists
  have hpk : π ^ k ≠ 0 := pow_ne_zero k h0
  have he : ((L.map (DistribMulAction.toAddMonoidHom V (π ^ k)) : AddSubgroup V) : Set V) =
      (fun x => π ^ k • x) '' (L : Set V) := AddSubgroup.coe_map _ _
  refine ⟨L.map (DistribMulAction.toAddMonoidHom V (π ^ k)), ⟨π ^ k, hpk, rfl⟩, ?_, ?_, ?_⟩
  · rw [he]
    exact (Homeomorph.smulOfNeZero (π ^ k) hpk).isOpenMap _ hLo
  · rw [he]
    exact hLc.image (continuous_const_smul _)
  · rw [he]
    rintro _ ⟨y, hy, rfl⟩
    exact hk y hy
end PI.VolStabS
