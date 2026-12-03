-- Prove2me | solution 1 for Formalism.L2.DIV.eigProj_mem_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:27.983493+00:00
-- url     : https://prove2.me/submissions/b40bee21-dca9-491c-89f9-0deae0271173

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
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b7.hex_e6.Thm_Formalism_L2_Col_eigProj_apply_of_mem
import Theorems.hex_80.hex_aa.Thm_Formalism_L2_Col_eigProj_apply_of_mem_not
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
open Formalism.L2.Col
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {op : I → Module.End K V}
namespace Formalism.L2.DIV
theorem _root_.solution [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → K) → Prop) {A : Submodule K V} (hA : ∀ i, A ≤ A.comap (op i)) {v : V} (hv : v ∈ A) :
    eigProj hc hs C v ∈ A := by
  let opA : I → Module.End K A := fun i => (op i).restrict (hA i)
  have hcA : PairComm opA := by
    intro i j
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun f : Module.End K V => f a.1) (hc i j).eq
  have hsA : SplitOver opA := fun i =>
    Module.End.genEigenspace_restrict_eq_top (hA i) (hs i)
  have htop := iSup_eigAt_eq_top hcA hsA
  have key : ∀ a : A, eigProj hc hs C a.1 ∈ A := by
    intro a
    have ha : a ∈ ⨆ x, eigAt opA x := by rw [htop]; exact Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem x a ha =>
      have h1 : a.1 ∈ eigAt op x := by
        rw [eigAt, Submodule.mem_iInf] at ha ⊢
        intro i
        have h2 := ha i
        rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict] at h2
        exact h2
      by_cases hx : C x
      · rw [eigProj_apply_of_mem hc hs (eigAt_le_eigSum hx h1)]
        exact a.2
      · rw [eigProj_apply_of_mem_not hc hs (eigAt_le_eigSum (C := fun x => ¬ C x) hx h1)]
        exact A.zero_mem
    | zero => simp
    | add a b _ _ iha ihb =>
      rw [Submodule.coe_add, map_add]
      exact A.add_mem iha ihb
  exact key ⟨v, hv⟩
end Formalism.L2.DIV
