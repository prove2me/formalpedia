-- Prove2me | solution 1 for GlobalTheory.Orb.IsCharFn.of_isUnitEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:51:02.024501+00:00
-- url     : https://prove2.me/submissions/81848e61-1580-4d1c-88a0-748b11d6ddd1

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_61.hex_a2.Thm_GlobalTheory_Orb_IsUnitEquiv_hasTrace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n V W : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [MeasurableSpace H]
  {ι : H →* Matrix n n ℂ} {μ : Measure H} {c : ℝ≥0}
variable [CompleteSpace V] [CompleteSpace W]
namespace GlobalTheory.Orb
namespace IsCharFn
theorem _root_.solution {π : H →* (V →L[ℂ] V)} {π' : H →* (W →L[ℂ] W)} (hπ : IsUnitEquiv π π') {Θ : H → ℂ}
    (h : IsCharFn ι μ π Θ) : IsCharFn ι μ π' Θ := ⟨h.1, h.2.1, fun f hf => hπ.hasTrace (h.2.2 f hf)⟩
end IsCharFn
end GlobalTheory.Orb
