-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.Lagr.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:58.997272+00:00
-- url     : https://prove2.me/submissions/b99c87de-528c-4c1a-89cb-f07abc3102a8

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {O : Type} [CommRing O] [IsDomain O]
namespace GlobalTheory.CompanionTheory.Ar.HT.Lagr
theorem _root_.solution {Q : Type} [AddCommGroup Q] [Module O Q]
    (hQ : Module.rank O Q < Cardinal.aleph0) (P : Submodule O Q)
    (h : Module.finrank O Q ≤ Module.finrank O P) (y : Q) : ∃ a : O, a ≠ 0 ∧ a • y ∈ P := by
  have hP : Module.rank O P < Cardinal.aleph0 := (Submodule.rank_le P).trans_lt hQ
  have h1 := HasRankNullity.rank_quotient_add_rank P
  have h2 : Module.rank O P = Module.rank O Q := by
    refine le_antisymm (Submodule.rank_le P) ?_
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hQ, ← Cardinal.cast_toNat_of_lt_aleph0 hP]
    exact Nat.cast_le.2 h
  have h3 : Module.rank O (Q ⧸ P) = 0 := by
    refine Cardinal.eq_of_add_eq_add_right (b := Module.rank O P) ?_ hP
    rw [h1, h2, zero_add]
  obtain ⟨a, ha, hy⟩ := rank_eq_zero_iff.1 h3 (Submodule.Quotient.mk y)
  exact ⟨a, ha, (Submodule.Quotient.mk_eq_zero P).1 (by rw [Submodule.Quotient.mk_smul]; exact hy)⟩
end GlobalTheory.CompanionTheory.Ar.HT.Lagr
