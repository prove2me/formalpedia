-- Prove2me | solution 1 for CVQKD.Discrete.physical_action
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:03.718525+00:00
-- url     : https://prove2.me/submissions/dfa21b78-4616-489c-8537-c299f343832b

import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_03.hex_22.Thm_CVQKD_Fock_modeUnionTensorIsometry_ket
import Theorems.hex_32.hex_1c.Thm_CVQKD_Purification_passiveAction_regroup
import Theorems.hex_34.hex_63.Thm_CVQKD_Purification_physicalEveEquiv_ket
import Theorems.hex_63.hex_d8.Thm_CVQKD_Purification_secondQuantization_block_kets

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open scoped TensorProduct

omit [CompleteSpace G] [CompleteSpace H] in
private theorem fiber_product (B : G →L[ℂ] H) (x : lp (fun _ : I => ℂ) 2) (y : G) :
    fiberMap I B (eveProduct x y) = eveProduct x (B y) := by
  apply lp.ext
  funext i
  rw [fiberMap_apply,eveProduct_apply,eveProduct_apply,map_smul]

private theorem split_sum_pair {M : Type*} (d e : Occupation M) :
    Finsupp.sumFinsuppEquivProdFinsupp (d.sumElim e) = (d,e) :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (d,e)

private theorem regrouped_product (n : ℕ) (x y : Space (ABModes n)) (v : PhysicalSpace n)
    (h : modeRename (regroupABCopy n) v = modeUnionTensorIsometry (x ⊗ₜ[ℂ] y)) :
    physicalEveEquiv n v = eveProduct x y := by
  apply lp.ext
  funext d
  apply lp.ext
  funext e
  have hh := congrArg (fun z : Space (ABModes n ⊕ ABModes n) => z (d.sumElim e)) h
  simp only [modeRename,occupationReindex_apply,Finsupp.equivCongrLeft_apply] at hh
  rw [physicalEveEquiv_apply,pairedOccupation,hh,modeUnionTensorIsometry_tmul_apply,
    split_sum_pair,eveProduct_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

private theorem physical_action_ket (n : ℕ) (U : ModeUnitary n) (d e : Occupation (ABModes n)) :
    physicalEveEquiv n (passiveAction n U (occupationKet (pairedOccupation n d e))) =
      eveProduct (abAction n U (occupationKet d)) (referenceAction n U (occupationKet e)) := by
  apply regrouped_product
  rw [passiveAction_regroup,modeRename_ket]
  have he : (Finsupp.equivCongrLeft (regroupABCopy n)) (pairedOccupation n d e) =
      d.sumElim e := (Finsupp.equivCongrLeft (regroupABCopy n)).apply_symm_apply _
  rw [Finsupp.equivCongrLeft_apply] at he
  rw [he,← modeUnionTensorIsometry_ket,secondQuantization_block_kets]
  rfl
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open scoped TensorProduct

theorem solution (n : ℕ) (U : ModeUnitary n) (v : PhysicalSpace n) :
    physicalEveEquiv n (passiveAction n U v) =
      eveABAction n U (fiberMap _ (referenceAction n U : CanonicalCopy n →L[ℂ] CanonicalCopy n)
        (physicalEveEquiv n v)) := by
  let B : Space (ABModes n) →L[ℂ] Space (ABModes n) := referenceAction n U
  have hh (d e : Occupation (ABModes n)) :
      physicalEveEquiv n (passiveAction n U (occupationKet (pairedOccupation n d e))) =
      eveABAction n U (fiberMap _ B (physicalEveEquiv n (occupationKet (pairedOccupation n d e)))) := by
    rw [physical_action_ket,physicalEveEquiv_ket,fiber_product,eveABAction_product]
    rfl
  let s := {x : PhysicalSpace n | physicalEveEquiv n (passiveAction n U x) =
    eveABAction n U (fiberMap _ B (physicalEveEquiv n x))}
  have hc : IsClosed s := isClosed_eq (by fun_prop) (by fun_prop)
  change v ∈ s
  rw [← hc.closure_eq]
  refine mem_closure_of_tendsto (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) v)
    (Filter.Eventually.of_forall ?_)
  intro t
  simp only [s,Set.mem_ofPred_eq,map_sum]
  apply Finset.sum_congr rfl
  intro f _
  obtain ⟨⟨d,e⟩,h⟩ := (pairedOccupationEquiv n).surjective f
  rw [pairedOccupationEquiv_apply] at h
  subst f
  have hk (z : Occupation (PhysicalModes n)) :
      (lp.single 2 z (v z) : PhysicalSpace n) = v z • occupationKet z := by
    apply lp.ext
    funext j
    simp [lp.single_apply,Pi.single_apply,mul_ite]
  simp only [hk,map_smul,hh]
