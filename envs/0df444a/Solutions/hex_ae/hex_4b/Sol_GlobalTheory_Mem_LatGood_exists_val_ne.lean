-- Prove2me | solution 1 for GlobalTheory.Mem.LatGood.exists_val_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:37.392189+00:00
-- url     : https://prove2.me/submissions/383f40c0-ac67-4af5-9b78-a68cc15e99d5

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_8f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroSmulMemAlt
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Theorems.hex_56.hex_ed.Thm_Formalism_L2_DIV_CSD_I_eq_sum
import Theorems.hex_ec.hex_74.Thm_Formalism_L2_DIV_CSD_I_injective
import Theorems.hex_7d.hex_77.Thm_GlobalTheory_Mem_LatGood_map_mulVec_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LatGood
variable {K : Type} [Field K] [NumberField K] [StarRing K] (C : CSD K)
theorem solution (φ : K →+* ℂ) (x : Fin C.dim → ℂ) (hx : x ≠ 0) :
    ∃ c, ((valMat C c).map φ) *ᵥ x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let B : Matrix (C.Cl × C.ιV) (Fin C.dim) K := Matrix.of fun p a => valMat C p.1 p.2 a
  have hB : Function.Injective B.mulVec := by
    intro u v huv
    apply C.I_injective
    funext c
    apply C.bV.repr.injective
    ext i
    have h1 := congrFun huv (c, i)
    simp only [Matrix.mulVec, dotProduct, B, valMat, Matrix.of_apply] at h1
    simp only [CSD.I_eq_sum, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finsupp.smul_apply, smul_eq_mul]
    simpa only [mul_comm] using h1
  apply hx
  apply map_mulVec_injective φ B hB
  rw [Matrix.mulVec_zero]
  funext p
  exact congrFun (hcon p.1) p.2
