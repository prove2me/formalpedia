-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.hasSum_sl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:38.725689+00:00
-- url     : https://prove2.me/submissions/a667974c-ada8-4be5-9868-a708935bf6b6

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_01.hex_77.Thm_GlobalTheory_ThK_Dbl_sl_mem
import Theorems.hex_e2.hex_00.Thm_GlobalTheory_WeilM_hasSum_thetaSum
import Theorems.hex_d9.hex_bb.Thm_GroundTheory_Automorphic_GJMatrix_tsum_algebraMap_eq_tsum_adelicFourierPi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution {Φ : (κ ⊕ κ → AF F) → ℂ} (h : Φ ∈ schA F (κ ⊕ κ)) :
    HasSum (fun ξ : (κ → F) × (κ → F) => adelicFourierPi F (sl (rt ξ.1) Φ) (rt ξ.2)) (thetaSum F Φ) := by
  have s : Summable fun ξ : (κ → F) × (κ → F) => adelicFourierPi F (sl (rt ξ.1) Φ) (rt ξ.2) :=
    (Equiv.sumArrowEquivProdArrow κ κ F).summable_iff.1 (sl_mem h).2
  let e : (κ → F) × (κ → F) ≃ (κ ⊕ κ → F) :=
      { toFun := fun p => Sum.elim (p.2 + p.1) p.2
        invFun := fun z => (z ∘ Sum.inl - z ∘ Sum.inr, z ∘ Sum.inr)
        left_inv := fun p => by simp
        right_inv := fun z => by funext i; cases i <;> simp }
  have t : HasSum (fun p : (κ → F) × (κ → F) => sl (rt p.1) Φ (rt p.2)) (thetaSum F Φ) := by
    convert e.hasSum_iff.2 (hasSum_thetaSum F h) using 2 with p
    refine congrArg Φ (funext fun i => ?_)
    cases i <;> simp [e]
  refine s.hasSum_iff.2 ?_
  rw [s.tsum_prod, ← t.tsum_eq, t.summable.tsum_prod]
  exact tsum_congr fun a => (tsum_algebraMap_eq_tsum_adelicFourierPi ((sl_mem h).1 (rt a))).symm
