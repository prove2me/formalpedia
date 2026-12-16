-- Prove2me | solution 1 for P2M_GlobalTheory_ThetaIsoGood_exists_zeta__6ff82cd79bdf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:50.278944+00:00
-- url     : https://prove2.me/submissions/06960381-8ae4-4a4a-9175-0edffc160086

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_37.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleFirstFactorStatement
import Definitions.hex_1d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunctionStatement
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeft
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_e8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersParabolicInduction
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_ThetaIsoGood_exists_zeta
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open GlobalTheory GlobalTheory.ThetaIsoGood
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThetaIsoGood
theorem _root_.solution (H : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (a a' : ℕ) (α β : kˣ →* ℂˣ)
    (h0 : IsSmU α) (h1 : IsSmU β) (hν : IsSmU (α / β)) (hu : IsUnram (α / β)) :
    ∃ P : (Matrix (Fin a) (Fin (a + a')) k → ℂ) →ₗ[ℂ]
        IndSp (pairPlace (N := a + a') ![a, a'] rfl) (ofChar (pairChar k ![a, a'] ![α, β])),
      (∀ y, ∃ Φ ∈ SB _, P Φ = y) ∧ (∃ Φ ∈ SB _, P Φ ≠ 0) ∧
      (∀ g, ∀ Φ ∈ SB _, P (omA (α / β) β g 1 Φ) = P Φ) ∧
      ∀ h, ∀ Φ ∈ SB _, P (omA (α / β) β 1 h Φ) = pairInd k (N := a + a') ![a, a'] rfl ![α, β] h (P Φ) :=
  exists_zeta H ![a, a'] ![α, β] h0 h1 hν hu
end GlobalTheory.ThetaIsoGood
