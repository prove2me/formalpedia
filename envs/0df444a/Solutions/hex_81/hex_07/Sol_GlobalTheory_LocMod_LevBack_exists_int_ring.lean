-- Prove2me | solution 1 for GlobalTheory.LocMod.LevBack.exists_int_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:02:32.507494+00:00
-- url     : https://prove2.me/submissions/ce4d63c3-973c-4f52-9afc-9c1a4d302727

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_0a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIterated
import Definitions.hex_58.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFrameConjIntegralSmulOfIntegral
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ba.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevel
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_2e.hex_5d.Thm_GlobalTheory_AdelicLatMove_finEmb_mul
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.LevBack
open GlobalTheory.FinPl (SplitPt)
open Formalism.L2.NTheta (IsIdemAt)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (framePos)
open GlobalTheory.SymBridge (IsOrd zPos)
open GlobalTheory.AdelicLatMove (finEmb finEmb_mul)
open Formalism.L2.DIV (blockTri blkOf blk2 upperLeftBlock resS oToS idS kP frGL St redFn)
namespace GlobalTheory.LocMod.LevBack
theorem _root_.solution {R : Type} [CommRing R] (O : Subring R) {f f' : R} (hf : f ∈ O) (hf' : f' ∈ O) {n : ℕ}
    (B X γ : GL (Fin n) R) (hγ : γ = B⁻¹ * X * B) (b0 : ∀ i j, (f + f') * (X.val - 1) i j = (X.val - 1) i j)
    (a1 : ∀ i j, (f • γ.val) i j ∈ O) (a2 : ∀ i j, (f • (γ⁻¹).val) i j ∈ O)
    (a3 : ∀ i j, (f' • γ.val) i j ∈ O) (a4 : ∀ i j, (f' • (γ⁻¹).val) i j ∈ O) :
    ∃ Y : GL (Fin n) O, Formalism.UG.bc O.subtype Y = γ ∧
      ∀ i j, (f + f') * ((Y.val i j : R) - (1 : Matrix _ _ R) i j) = (Y.val i j : R) - (1 : Matrix _ _ R) i j := by
  have b0' : (f + f') • (X.val - 1) = X.val - 1 := Matrix.ext b0
  have b1 : (f + f') • (γ.val - 1) = γ.val - 1 := by
    have e : γ.val - 1 = (B⁻¹).val * (X.val - 1) * B.val := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul, hγ, Units.val_mul, Units.val_mul]
    rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, b0']
  have b2 : (f + f') • ((γ⁻¹).val - 1) = (γ⁻¹).val - 1 := by
    have e : (γ⁻¹).val - 1 = -((γ⁻¹).val * (γ.val - 1)) := by
      rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]
    rw [e, smul_neg, ← Matrix.mul_smul, b1]
  have key : ∀ A : Matrix (Fin n) (Fin n) R, (f + f') • (A - 1) = A - 1 → (∀ i j, (f • A) i j ∈ O) →
      (∀ i j, (f' • A) i j ∈ O) → ∀ i j, A i j ∈ O := fun A c1 c2 c3 i j => by
    have c4 : (f + f') * (A i j - (1 : Matrix _ _ R) i j) = A i j - (1 : Matrix _ _ R) i j := congrFun (congrFun c1 i) j
    have c5 : A i j = f * A i j + f' * A i j + (1 - (f + f')) * (1 : Matrix _ _ R) i j := by
      linear_combination -c4
    rw [c5]
    refine add_mem (add_mem (c2 i j) (c3 i j)) (mul_mem (sub_mem (one_mem _) (add_mem hf hf')) ?_)
    rw [one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let Ym : Matrix (Fin n) (Fin n) O := fun i j => ⟨_, key _ b1 a1 a3 i j⟩
  let Ym' : Matrix (Fin n) (Fin n) O := fun i j => ⟨_, key _ b2 a2 a4 i j⟩
  have hm : Ym.map O.subtype = γ.val := rfl
  have hm' : Ym'.map O.subtype = (γ⁻¹).val := rfl
  have inj : Function.Injective (fun M : Matrix (Fin n) (Fin n) O => M.map O.subtype) := by
    intro M N h
    ext i j
    exact congrFun (congrFun h i) j
  have e1 : Ym * Ym' = 1 := inj (by
    show (Ym * Ym').map O.subtype = (1 : Matrix _ _ O).map O.subtype
    rw [Matrix.map_mul, hm, hm', Units.mul_inv, Matrix.map_one _ O.subtype.map_zero O.subtype.map_one])
  have e2 : Ym' * Ym = 1 := inj (by
    show (Ym' * Ym).map O.subtype = (1 : Matrix _ _ O).map O.subtype
    rw [Matrix.map_mul, hm, hm', Units.inv_mul, Matrix.map_one _ O.subtype.map_zero O.subtype.map_one])
  exact ⟨⟨Ym, Ym', e1, e2⟩, Units.ext hm, fun i j => congrFun (congrFun b1 i) j⟩
end GlobalTheory.LocMod.LevBack
