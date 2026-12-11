-- Prove2me | solution 1 for GlobalTheory.BranchFamily.emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:00:43.004828+00:00
-- url     : https://prove2.me/submissions/de8dc20e-bad3-4bbe-b4d4-381e8f1d5764

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSmulOfUnitaryEquivariant
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPiTensorMvPolynomialEquivBlocks
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BranchingMultiplicityOneUnitaryFamilies
import Theorems.hex_d8.hex_63.Thm_GlobalTheory_BranchFamily_fnOf_inj
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.BranchFamily
open MvPolynomial
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.BranchFamily
theorem _root_.solution {N : ℕ} (G : ι → Matrix (Fin N) (Fin N) ℂ) (lam : ι → DomWeight N)
    (e : PiTensorProduct ℂ (fun _ : ι => MvPolynomial (Fin N × Fin N) ℂ) ≃ₗ[ℂ] MvPolynomial (ι × Fin N × Fin N) ℂ)
    (hI : Function.Injective (e.toLinearMap ∘ₗ PiTensorProduct.map fun τ => (delSq ℂ N (lam τ)).subtype)) :
    Function.Injective (emb G lam e) := by
  intro x x' h
  apply hI
  rw [← sub_eq_zero]
  apply fnOf_inj G (shiftOf lam)
  intro y
  have := congrFun h y
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  exact this
end GlobalTheory.BranchFamily
