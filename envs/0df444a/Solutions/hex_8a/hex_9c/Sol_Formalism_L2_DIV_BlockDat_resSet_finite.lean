-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.resSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:50.368664+00:00
-- url     : https://prove2.me/submissions/b57c47d8-36f8-47a3-a91b-63e07042ce56

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_1a.hex_5b.Thm_Formalism_L2_DIV_BlockDat_blockProd_ne_zero
import Theorems.hex_09.hex_07.Thm_Formalism_L2_DIV_BlockDat_exists_of_partF_ne_bot
import Theorems.hex_fd.hex_32.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_bot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution (hc : Col.PairComm B.op) (X : Finset (G → K)) : (B.resSet X).Finite := by
  classical
  obtain ⟨F, hF⟩ := Col.exists_finset_occurs hc
  have hex : ∀ Sg ∈ B.resSet X, ∃ x, B.HasRes Sg x ∧ Col.Occurs B.op x := by
    intro Sg hSg
    refine B.exists_of_partF_ne_bot fun h0 => hSg.2 ?_
    rw [h0, good_part_coordinates_bot]
  let f : (Pl0 → K[X]) → (B.Pl × ℕ → K) := fun Sg =>
    if h : Sg ∈ B.resSet X then (hex Sg h).choose else 0
  have hf : ∀ Sg (h : Sg ∈ B.resSet X), B.HasRes Sg (f Sg) ∧ Col.Occurs B.op (f Sg) := by
    intro Sg h
    simp only [f, dif_pos h]
    exact (hex Sg h).choose_spec
  refine Set.Finite.of_injOn (f := f) (t := (F : Set (B.Pl × ℕ → K))) ?_ ?_ F.finite_toSet
  · intro Sg h
    exact Finset.mem_coe.2 ((hF _).1 (hf Sg h).2)
  · intro Sg h Sg' h' e
    funext P0
    by_cases hP : P0 ∈ Set.range B.pl
    · obtain ⟨P, rfl⟩ := hP
      have h1 := (hf Sg h).1 P
      have h2 := (hf Sg' h').1 P
      rw [e] at h1
      exact mul_right_cancel₀ (B.blockProd_ne_zero P) (h1.symm.trans h2)
    · rw [h.1 P0 hP, h'.1 P0 hP]
end Formalism.L2.DIV.BlockDat
