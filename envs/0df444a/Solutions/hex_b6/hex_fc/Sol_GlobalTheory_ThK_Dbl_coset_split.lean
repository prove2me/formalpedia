-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.coset_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:18.605769+00:00
-- url     : https://prove2.me/submissions/ec4ce101-3faa-43f5-a161-f96b67ff07e3

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_b4.hex_67.Thm_GroundTheory_Global_cosetIndicator_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global
theorem solution (J) (b : κ ⊕ κ → Af F) (a : κ → Af F) :
    (fun u => finiteTensor (fun i => cosetIndicator J (b i)) (Sum.elim (u + a) u)) =
      finiteTensor (fun i => cosetIndicator J (b (.inl i) - b (.inr i))) a •
        finiteTensor fun i => cosetIndicator J (b (.inr i)) := by
  funext u
  simp only [finiteTensor, Fintype.prod_sum_type, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr, cosetIndicator_apply, Pi.add_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : u i - b (.inr i) ∈ idealFiniteAdeles J
  · simp only [show u i + a i - b (.inl i) = (u i - b (.inr i)) + (a i - (b (.inl i) - b (.inr i))) by ring,
      AddSubgroup.add_mem_cancel_left _ h]
    congr
  · simp [h]
