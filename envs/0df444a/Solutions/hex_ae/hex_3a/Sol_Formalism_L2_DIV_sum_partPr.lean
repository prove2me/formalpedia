-- Prove2me | solution 1 for Formalism.L2.DIV.sum_partPr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:34.889+00:00
-- url     : https://prove2.me/submissions/ac87c249-fe7f-4ef5-9102-0ea77575f681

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
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.DIV
theorem _root_.solution (t : Bs.Tup) (hi : iSupIndep (Df.Qp t)) (ht : (⨆ p, Df.Qp t p) = ⊤) :
    ∑ p, partPr Df t p = 1 := by
  classical
  have hc : ∀ p, IsCompl (Df.Qp t p) (⨆ (p' : Bs.Ix) (_ : p' ≠ p), Df.Qp t p') := by
    intro p
    refine ⟨hi p, ?_⟩
    rw [codisjoint_iff, ← iSup_split_single (Df.Qp t) p, ht]
  have hp : ∀ p, partPr Df t p =
      LinearMap.toMatrix' ((Df.Qp t p).subtype ∘ₗ Submodule.projectionOnto _ _ (hc p)) := by
    intro p
    unfold partPr
    rw [dif_pos (hc p)]
  simp_rw [hp, ← map_sum]
  rw [← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ p, Df.Qp t p := by rw [ht]; exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem q y hy =>
    rw [LinearMap.sum_apply, Finset.sum_eq_single q, LinearMap.id_apply]
    · simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [Submodule.projectionOnto_apply_left (hc q) ⟨y, hy⟩]
    · intro p _ hpq
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [(Submodule.projectionOnto_apply_eq_zero_iff (hc p)).2
        (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem (Ne.symm hpq) hy))]
      rfl
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, iha, ihb, map_add]
end Formalism.L2.DIV
