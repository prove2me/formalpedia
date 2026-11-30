-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Desc.small_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:57:07.018866+00:00
-- url     : https://prove2.me/submissions/9ee6a5e4-ef10-4bd1-9b33-c0c4ffcfac55

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_19.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBoundedStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_a8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.UnitLemma.Desc
theorem _root_.solution (K : UQ) : K.Small (Nat.card (IsLocalRing.ResidueField K.O) : K.O) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : ((Nat.card (IsLocalRing.ResidueField K.O) : ℕ) : K.E) = 0 := by
      rw [← map_natCast (algebraMap K.O K.E), h, map_zero]
    rw [Nat.cast_eq_zero] at h'
    exact (Nat.card_pos (α := IsLocalRing.ResidueField K.O)).ne' h'
  · rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    haveI := Fintype.ofFinite (IsLocalRing.ResidueField K.O)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero _
  · rw [map_natCast, map_natCast]
end GlobalTheory.UnitLemma.Desc
