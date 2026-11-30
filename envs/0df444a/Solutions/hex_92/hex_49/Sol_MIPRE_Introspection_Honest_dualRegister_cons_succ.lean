-- Prove2me | solution 1 for MIPRE.Introspection.Honest.dualRegister_cons_succ
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T03:39:32.920665+00:00
-- url     : https://prove2.me/submissions/f5116eb8-e2fe-4e24-be5e-e4a7097b788f

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/AdaptiveDualMarginal.lean (solution of MIPRE.Introspection.Honest.dualRegister_cons_succ);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_72.hex_08.Def_MIPRE_Foundations_Introspection_ConditionalNormalizer
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks
import Definitions.hex_c0.hex_ee.Def_MIPRE_Foundations_Introspection_HonestHidingAcceptance
import Definitions.hex_89.hex_84.Def_MIPRE_Foundations_Introspection_HidingMaps
import Definitions.hex_3e.hex_f1.Def_MIPRE_Foundations_Introspection_ConditionalNormalizerIdeal
import Definitions.hex_e7.hex_72.Def_MIPRE_Foundations_Introspection_AdaptivePrefixFactor
import Definitions.hex_f0.hex_9e.Def_MIPRE_Foundations_Introspection_TypedPrefixChain
import Definitions.hex_d4.hex_77.Def_MIPRE_Foundations_Introspection_ReadChainMaps
import Definitions.hex_5d.hex_e6.Def_MIPRE_Foundations_Introspection_ReadRigidity
import Definitions.hex_ec.hex_e4.Def_MIPRE_Foundations_Introspection_AdaptiveDualMarginal
import Theorems.hex_f9.hex_8e.Thm_MIPRE_CL_proj_add_proj_compl
import Theorems.hex_4a.hex_02.Thm_MIPRE_Introspection_Honest_coarseOp_comp
import Theorems.hex_3e.hex_86.Thm_MIPRE_Introspection_Honest_hideRegister_entry_supported
import Theorems.hex_8a.hex_2d.Thm_MIPRE_Introspection_linear_measurement_isPVM
import Theorems.hex_3d.hex_8c.Thm_MIPRE_Weyl_isWeylFamily_wX
import Theorems.hex_b3.hex_76.Thm_MIPRE_sum_kronecker_left

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Introspection
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
variable [Field F]
theorem coordinateInsert_restrict (U : Finset ι) (v : ι → F) :
    coordinateInsert U (coordinateRestrict U v) = CL.proj U v := by
  funext i
  by_cases hi : i ∈ U
  · simp only [coordinateInsert, coordinateRestrict, LinearMap.coe_mk, AddHom.coe_mk,
      dif_pos hi, Equiv.symm_apply_apply, CL.proj_apply, if_pos hi]
  · simp only [coordinateInsert, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hi,
      CL.proj_apply, if_neg hi]
end
end MIPRE.Introspection

namespace MIPRE.Introspection.CLChecks
noncomputable section
open Finset Classical
variable {F ι A : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
/-- Even an arbitrary claimed output selects registers inside the presentation's support. -/
theorem prefixRegister_subset {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) : prefixRegister P k y ⊆ T := by
  induction P generalizing T k y with
  | zero => cases k <;> simp [prefixRegister]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      apply union_subset hP.1
      exact (ih _ (hP.2 _) k _).trans sdiff_subset
end
end MIPRE.Introspection.CLChecks

namespace MIPRE.Introspection.CLChecks
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem factorOfPrefix_subset_prefixRegister (P : CL.CLFun F ι ℓ)
    (k : ℕ) (y : ι → F) :
    P.factorOfPrefix k y ⊆ prefixRegister P (k + 1) y := by
  induction P generalizing k y with
  | zero => simp
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      exact (ih _ k _).trans (subset_union_right (s₁ := S))
end
end MIPRE.Introspection.CLChecks

namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem dualLabel_join {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (a : HideLabel F ι) (ha : CL.proj (V \ S) a.1 = a.1) :
    dualLabel (.cons S L next) (k + 1) (joinHide S (z, a)) =
      (coordinateInsert S z.1 + a.1,
        CL.proj ((next (coordinateInsert S z.1)).factorOfPrefix k a.1) a.2.1) := by
  have hp := proj_local_add z.1 a.1 ha
  have hs : (next (coordinateInsert S z.1)).factorOfPrefix k a.1 ⊆ V \ S :=
    (CLChecks.factorOfPrefix_subset_prefixRegister _ _ _).trans
      (CLChecks.prefixRegister_subset (h.2 _) _ _)
  simp only [dualLabel, joinHide, CL.CLFun.factorOfPrefix_cons_succ, hp.1, hp.2]
  congr 1
  ext i
  by_cases hi : i ∈ (next (coordinateInsert S z.1)).factorOfPrefix k a.1
  · have hiS := (mem_sdiff.mp (hs hi)).2
    simp [CL.proj_apply, coordinateInsert, hiS]
  · simp [CL.proj_apply, hi]
end
end MIPRE.Introspection.Honest

namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem dualLabel_join_eq_iff {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (a : HideLabel F ι) (ha : CL.proj (V \ S) a.1 = a.1) (y yp : ι → F) :
    dualLabel (.cons S L next) (k + 1) (joinHide S (z, a)) = (y, yp) ↔
      z.1 = coordinateRestrict S y ∧
        dualLabel (next (coordinateInsert S z.1)) k a = (CL.proj Sᶜ y, yp) := by
  rw [dualLabel_join L next h k z a ha]
  simp only [Prod.mk.injEq, dualLabel]
  constructor
  · rintro ⟨hy, hd⟩
    have hp := proj_local_add z.1 a.1 ha
    rw [hy] at hp
    refine ⟨?_, hp.2.symm, hd⟩
    have he := congrArg (coordinateRestrict S) hp.1
    simpa only [← coordinateInsert_restrict, coordinateRestrict_insert] using he.symm
  · rintro ⟨hz, hy, hd⟩
    refine ⟨?_, hd⟩
    rw [hz, hy, coordinateInsert_restrict, CL.proj_add_proj_compl]
end
end MIPRE.Introspection.Honest

namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem localRead_sum_dual {S : Finset ι} (L : CL.RegLinear F S)
    (a : Fin (Fintype.card S) → F) :
    (∑ b, localRead L (a,b)) = synOf wZ (coordinateLinear L) a := by
  simp only [localRead, ← Finset.mul_sum]
  rw [(linear_measurement_isPVM wX isWeylFamily_wX (CL.lperp (coordinateLinear L))).sum_eq_one,
    mul_one]
end
end MIPRE.Introspection.Honest

namespace MIPRE.Introspection.Honest
noncomputable section
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
theorem coarseOp_registerOp {I J A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : I ≃ J) (f : A → B)
    (M : A → Matrix J J ℂ) (b : B) :
    coarseOp f (fun a => registerOp e (M a)) b = registerOp e (coarseOp f M b) := by
  ext i j
  simp only [coarseOp, Matrix.sum_apply, registerOp_apply]
end
end MIPRE.Introspection.Honest

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Introspection.Honest
open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
set_option backward.isDefEq.respectTransparency false in
theorem _root_.solution {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ) (y yp : ι → F) :
    dualRegister (.cons S L next) (k + 1) V h (y,yp) =
      registerOp (coordinateSplit S V h.1)
        (synOf wZ (coordinateLinear L) (coordinateRestrict S y) ⊗ₖ
          dualRegister (next (CL.proj S y)) k (V \ S) (h.2 _) (CL.proj Sᶜ y,yp)) := by
  change coarseOp (dualLabel (.cons S L next) (k+1))
    (fun a => registerOp (coordinateSplit S V h.1)
      (coarseOp (joinHide S) (adaptiveTensor (localRead L)
        (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S) (h.2 _))) a)) (y,yp) = _
  rw [coarseOp_registerOp, coarseOp_comp]
  apply congrArg (registerOp (coordinateSplit S V h.1))
  have hm : coarseOp (dualLabel (.cons S L next) (k+1) ∘ joinHide S)
      (adaptiveTensor (localRead L)
        (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S) (h.2 _))) (y,yp) =
      ∑ b, localRead L (coordinateRestrict S y,b) ⊗ₖ
        dualRegister (next (CL.proj S y)) k (V \ S) (h.2 _) (CL.proj Sᶜ y,yp) := by
    ext x x'
    simp only [coarseOp, dualRegister, fibSum, Matrix.sum_apply, Finset.sum_filter,
      Fintype.sum_prod_type, adaptiveTensor, Matrix.kroneckerMap_apply, Function.comp_apply,
      matrix_ite_entry_AdaptiveDualMarginal, Matrix.zero_apply]
    have ht (a b : Fin (Fintype.card S) → F) (u : HideLabel F ι) :
        (if dualLabel (.cons S L next) (k+1) (joinHide S ((a,b),u)) = (y,yp) then
          localRead L (a,b) x.1 x'.1 *
            hideRegister (next (coordinateInsert S a)) k (V \ S) (h.2 _) u x.2 x'.2 else 0) =
        (if a = coordinateRestrict S y then localRead L (a,b) x.1 x'.1 *
          (if dualLabel (next (coordinateInsert S a)) k u = (CL.proj Sᶜ y,yp) then
            hideRegister (next (coordinateInsert S a)) k (V \ S) (h.2 _) u x.2 x'.2 else 0) else 0) := by
      by_cases hz : hideRegister (next (coordinateInsert S a)) k (V \ S) (h.2 _) u x.2 x'.2 = 0
      · simp [hz]
      · have hu := (hideRegister_entry_supported (next (coordinateInsert S a)) k
          (V \ S) (h.2 _) u x.2 x'.2 hz).1
        simp only [dualLabel_join_eq_iff L next h k (a,b) u hu]
        by_cases ha : a = coordinateRestrict S y <;>
          by_cases hb : dualLabel (next (coordinateInsert S a)) k u = (CL.proj Sᶜ y,yp) <;>
          simp [ha, hb]
    simp_rw [ht]
    simp [Finset.mul_sum, mul_ite, coordinateInsert_restrict]
  rw [hm, ← sum_kronecker_left, localRead_sum_dual]
end MIPRE.Introspection.Honest
