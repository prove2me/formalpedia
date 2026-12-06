-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphSupp.PsBridge.valuation_uniformizerUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:10.475513+00:00
-- url     : https://prove2.me/submissions/d6bf5b27-5d59-4774-81e9-a3a334490558

import Mathlib
import Definitions.hex_cb.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ExponentSeparationLemma_ExponentSeparation
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_47.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedInPrincipalSeries
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.SplitWeil
open GroundTheory.Automorphic.Spherical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphSupp GlobalTheory.CompanionTheory.SphSupp.PsBridge
open ValuativeRel Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SphSupp.PsBridge
theorem _root_.solution :
    valuation k ((uniformizerUnit k : kˣ) : k) = ValuativeRel.uniformizer k := by
  apply le_antisymm
  · exact le_uniformizer_iff.2 (GLnLocal.valuation_uniformizer_lt_one k)
  · obtain ⟨ϖ, hϖ⟩ := valuation_surjective (ValuativeRel.uniformizer k)
    have hlt : valuation k ϖ < 1 := hϖ ▸ uniformizer_lt_one
    let y : 𝒪[k] := ⟨ϖ, hlt.le⟩
    have hy : y ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ 1 := by
      rw [pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one]
      exact hlt.ne
    have h := (GLnLocal.mem_maximalIdeal_pow_iff k).1 hy
    rw [pow_one] at h
    rw [← hϖ]
    exact h
end GlobalTheory.CompanionTheory.SphSupp.PsBridge
