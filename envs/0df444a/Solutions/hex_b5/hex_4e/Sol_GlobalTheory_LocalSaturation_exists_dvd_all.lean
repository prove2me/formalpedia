-- Prove2me | solution 1 for GlobalTheory.LocalSaturation.exists_dvd_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:29:27.744133+00:00
-- url     : https://prove2.me/submissions/40679708-6a62-4687-a5a4-321c8c4e6edb

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalSaturation
variable {O Λ X Y : Type} [CommRing O] [CommRing Λ] (ι : O →+* Λ) (F : Submodule O (X → Y → O))
variable [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.LocalSaturation
theorem _root_.solution (c : X → Y → O) (hc : c ≠ 0) :
    ∃ x₀ y₀, c x₀ y₀ ≠ 0 ∧ ∀ x y, c x₀ y₀ ∣ c x y := by
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hc
  obtain ⟨y₁, hy₁⟩ := Function.ne_iff.1 hx₁
  haveI : Nonempty (X × Y) := ⟨(x₁, y₁)⟩
  let p := Function.argmin fun p : X × Y => IsDiscreteValuationRing.addVal O (c p.1 p.2)
  have hp : ∀ x y, c p.1 p.2 ∣ c x y := fun x y =>
    IsDiscreteValuationRing.addVal_le_iff_dvd.1
      (Function.argmin_le (fun p : X × Y => IsDiscreteValuationRing.addVal O (c p.1 p.2)) (x, y))
  refine ⟨p.1, p.2, fun h => hy₁ ?_, hp⟩
  have := hp x₁ y₁
  rwa [h, zero_dvd_iff] at this
end GlobalTheory.LocalSaturation
