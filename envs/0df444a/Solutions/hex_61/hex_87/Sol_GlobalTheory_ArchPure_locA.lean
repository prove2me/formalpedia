-- Prove2me | solution 1 for GlobalTheory.ArchPure.locA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:45.023919+00:00
-- url     : https://prove2.me/submissions/6585ffda-77bd-4f6d-a77a-3c85b3cc4ccf

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_1f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSupportCompactInvarianceStatement
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartitionOfUnitySupportStatement
import Definitions.hex_51.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaLocalAction
import Theorems.hex_28.hex_62.Thm_GlobalTheory_T_adelic_schwartz_support_compact_invariance


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.ArchPure
open Matrix
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ArchPure
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ], ∀ Φ ∈ GlobalTheory.WeilM.schA F κ,
    ∃ (C K : Set (κ → Af F)), IsCompact C ∧ IsOpen K ∧ (0 : κ → Af F) ∈ K ∧
      (∀ x : κ → AF F, Φ x ≠ 0 → (fun i => (x i).2) ∈ C) ∧
      ∀ x x' : κ → AF F, (∀ i, (x i).1 = (x' i).1) → (fun i => (x' i).2 - (x i).2) ∈ K → Φ x' = Φ x := GlobalTheory.T.adelic_schwartz_support_compact_invariance
end GlobalTheory.ArchPure
