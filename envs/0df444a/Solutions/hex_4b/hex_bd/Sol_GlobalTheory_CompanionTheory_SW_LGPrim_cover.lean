-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.LGPrim.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:52:30.783711+00:00
-- url     : https://prove2.me/submissions/8b9955f5-227e-45d9-b75e-a64fb8348da8

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f0.hex_f4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteFieldQuadraticFormPointCountStatement
import Definitions.hex_aa.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasureStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Theorems.hex_82.hex_73.Thm_GlobalTheory_CompanionTheory_SW_LGPrim_res_eq_zero_iff
import Theorems.hex_b8.hex_a1.Thm_GlobalTheory_CompanionTheory_SW_LGPrim_res_eq_iff
import Theorems.hex_66.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_LGPrim_res_lift
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LGPrim
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "𝓴" => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers F v)
local notation "res" => IsLocalRing.residue (HeightOneSpectrum.adicCompletionIntegers F v)
namespace GlobalTheory.CompanionTheory.SW.LGPrim
theorem _root_.solution {ι : Type} (x : ι → Fv F v) :
    ((∀ i, x i ∈ 𝒪) ∧ ∃ i, Valued.v (x i) = 1) ↔
      ∃ y : ι → 𝓴, y ≠ 0 ∧ ∀ i, Valued.v (x i - lf y i) < 1 := by
  constructor
  · rintro ⟨hx, i₀, hi₀⟩
    refine ⟨fun i => res ⟨x i, hx i⟩, ?_, fun i => ?_⟩
    · intro h0
      have h1 := (res_eq_zero_iff (⟨x i₀, hx i₀⟩ : 𝒪)).1 (congrFun h0 i₀)
      exact absurd hi₀ (ne_of_lt h1)
    · exact (res_eq_iff (⟨x i, hx i⟩ : 𝒪) (lift _)).1 (res_lift _).symm
  · rintro ⟨y, hy, h⟩
    have hx : ∀ i, x i ∈ 𝒪 := by
      intro i
      have e : x i = (x i - lf y i) + lf y i := by ring
      show Valued.v (x i) ≤ 1
      rw [e]
      exact Valuation.map_add_le _ (h i).le (lift (y i)).2
    refine ⟨hx, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine ⟨i, le_antisymm (hx i) (not_lt.1 fun hlt => hi ?_)⟩
    have e : res (⟨x i, hx i⟩ : 𝒪) = y i := by
      rw [(res_eq_iff (⟨x i, hx i⟩ : 𝒪) (lift (y i))).2 (h i), res_lift]
    rw [← e]
    exact (res_eq_zero_iff _).2 hlt
end GlobalTheory.CompanionTheory.SW.LGPrim
