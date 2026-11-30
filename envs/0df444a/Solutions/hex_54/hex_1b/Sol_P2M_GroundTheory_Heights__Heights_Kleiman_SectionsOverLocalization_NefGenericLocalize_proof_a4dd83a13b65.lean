-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefGenericLocalize_proof_a4dd83a13b65
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:37.71939+00:00
-- url     : https://prove2.me/submissions/9f4bbd0a-8c04-474e-9b5e-6a975a3a2b54

import Mathlib
import Definitions.hex_5f.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericLocalizeSt
import Definitions.hex_fc.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefExtendIsoSt
import Definitions.hex_45.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LocalizeBundleSt
import Definitions.hex_14.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LocalizeNefAboveSt
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_21.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefGenericLocalize
import Theorems.hex_5f.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isUnit_algebraMap_primeCompl_f18e3a03a598
import Theorems.hex_2c.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_span_extend_span_c9691f2c572e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace NefGenericLocalize
theorem _root_.solution (hI : NefExtendIso.Statement) (hB : LocalizeBundle.Statement)
    (hN : LocalizeNefAbove.Statement) : NefGenericLocalize.Statement := by
  intro hD S _ _ F _ _ _ Ω _ _ _ _ N x M 𝔪 h𝔪 hM
  by_cases h0 : 𝔪 = ⊥
  · subst h0
    refine hI S F Ω N x M.toSubSystem
      ⟨IsFractionRing.injective S F, IsFractionRing.surjective_iff_isField.mpr (Ring.isField_iff_maximal_bot.mpr h𝔪)⟩ ?_
    rw [Ideal.map_bot] at hM
    exact hM
  · have hinj : Function.Injective (algebraMap S Ω) := by
      rw [IsScalarTower.algebraMap_eq S F Ω]
      exact (algebraMap F Ω).injective.comp (IsFractionRing.injective S F)
    let O := Localization.AtPrime 𝔪
    let _ : Algebra O Ω :=
      (IsLocalization.lift (M := 𝔪.primeCompl) (S := O) (isUnit_algebraMap_primeCompl 𝔪 hinj)).toAlgebra
    let _ : Algebra O F := (IsLocalization.lift (M := 𝔪.primeCompl) (S := O)
      (isUnit_algebraMap_primeCompl 𝔪 (IsFractionRing.injective S F))).toAlgebra
    have : IsScalarTower S O Ω := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp _).symm
    have : IsScalarTower S O F := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp _).symm
    have : IsScalarTower O F Ω := IsScalarTower.of_algebraMap_eq' <|
      IsLocalization.ringHom_ext 𝔪.primeCompl <| by
        rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
          ← IsScalarTower.algebraMap_eq]
    have : IsFractionRing O F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔪.primeCompl O F
    have : IsDiscreteValuationRing O := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S h0 O
    obtain ⟨M', hM'⟩ := hB S 𝔪 O Ω N x M
    have hN' := hN S 𝔪 O Ω N x M.toSubSystem hM
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 O, ← hM'] at hN'
    convert hD O F Ω N x M' hN' using 1
    refine Kleiman.SubSystem.ext_sub fun I => ?_
    change Submodule.span (Kleiman.chartRing F x I) (M.sub I : Set Ω) =
      Submodule.span (Kleiman.chartRing F x I) (M'.sub I : Set Ω)
    rw [show M'.sub I = (M.toSubSystem.baseChange O).sub I by rw [← hM']]
    exact (Kleiman.span_extend_span I _).symm
end NefGenericLocalize
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
