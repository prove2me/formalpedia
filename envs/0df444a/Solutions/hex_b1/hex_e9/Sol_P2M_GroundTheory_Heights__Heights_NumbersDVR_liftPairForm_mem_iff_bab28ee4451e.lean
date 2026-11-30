-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_liftPairForm_mem_iff_bab28ee4451e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:47:51.15811+00:00
-- url     : https://prove2.me/submissions/b2090cc6-ea75-4d66-9d98-603647aed283

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_c7.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pointConeMap_liftPairForm_d66de73c826c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} {ι : K → Type} {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {M M' : ℕ} {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {y : (Σ k, ι k) → Ω} {pt : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ}
    (hpt : ∀ p : Σ k, ι k, pt ⟨some (some p.1), p.2⟩ = algebraMap Ω Φ (y p)) (f : MRing ι O) :
    liftPairForm M M' f ∈ pointIdeal O pt ↔ f ∈ pointIdeal O y := by
  unfold pointIdeal
  rw [RingHom.mem_ker, RingHom.mem_ker]
  rw [pointConeMap_liftPairForm hpt]
  have hinj : Function.Injective (fun k : K => (some (some k) : Option (Option K))) :=
    fun a b h => Option.some_injective _ (Option.some_injective _ h)
  constructor
  · intro h
    have h' : MvPolynomial.map (algebraMap Ω Φ) (pointConeMap O y f) = 0 :=
      rename_injective _ hinj (by rw [h, map_zero])
    exact map_injective _ (algebraMap Ω Φ).injective (by rw [h', map_zero])
  · intro h
    rw [h, map_zero, map_zero]
end GroundTheory.Heights₂.Heights.NumbersDVR
