-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContractVolume.le_valuation_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:45:52.607311+00:00
-- url     : https://prove2.me/submissions/4827a493-bccb-44b9-bcba-960630f19889

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImagePrincipalPosLtTop
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotone
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cb.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBound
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractVolume
open ValuativeRel Matrix MeasureTheory GroundTheory.Automorphic.GLnLocal
namespace GlobalTheory.CompanionTheory.ContractVolume
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (x : k) (hx : valuation k x < 1) :
    valuation k x ≤ valuation k ((uniformizer k : 𝒪[k]) : k) := by
  have hxi : x ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).2 hx.le
  have h1 : (⟨x, hxi⟩ : 𝒪[k]) ∈ IsLocalRing.maximalIdeal 𝒪[k] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hx
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (irreducible_uniformizer k),
    Ideal.mem_span_singleton] at h1
  exact (Valuation.integer.integers (valuation k)).le_of_dvd h1
end GlobalTheory.CompanionTheory.ContractVolume
