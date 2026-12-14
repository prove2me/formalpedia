-- Prove2me | solution 1 for GlobalTheory.LatticeMembershipValuation.mulVec_mem_latV
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:55:41.930738+00:00
-- url     : https://prove2.me/submissions/75aa12df-e5b0-4fed-9c69-02ab4457a1d2

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacter
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_b6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnMemLatticeIffIdeal
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_fb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMatrixOfIsLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.LatticeMembershipValuation
open GlobalTheory.FinPl (SplitPt Frame)
open GlobalTheory.SeeSaw (idV FI)
variable {D : D7}

theorem solution {S S' : HSp D} {L : Lat S} {L' : Lat S'} (P : Matrix (Fin S'.rank) (Fin S.rank) D.host.E)
    (h : ∀ x ∈ L, P *ᵥ x ∈ L') {v : GlobalTheory.FinPl.Pl D} {Y : Fin S.rank → AE D} (hY : Y ∈ latV S L (· = v)) :
    P.map (incA D) *ᵥ Y ∈ latV S' L' (· = v) := by
  have hgen : ∀ (c : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF D.host.F) (a : D.host.E) (x : Fin S.rank → D.host.E),
      (P.map (incA D) *ᵥ fun i => c ⊗ₜ[D.host.F] (a * x i)) =
        fun k => c ⊗ₜ[D.host.F] (a * (P *ᵥ x) k) := by
    intro c a x
    funext k
    simp only [Matrix.mulVec, _root_.dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (1 ⊗ₜ[D.host.F] P k i) * (c ⊗ₜ[D.host.F] (a * x i)) = c ⊗ₜ[D.host.F] (a * (P k i * x i))
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_left_comm]
  unfold GlobalTheory.FinPl.latV GlobalTheory.FinPl.latMul at hY ⊢
  induction hY using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨α, hα, hsupp, a, ha, x, hx, rfl⟩ := hy
    apply AddSubgroup.subset_closure
    exact ⟨α, hα, hsupp, a, ha, P *ᵥ x, h x hx, hgen _ a x⟩
  | zero =>
    rw [Matrix.mulVec_zero]
    exact AddSubgroup.zero_mem _
  | add y z _ _ hy hz =>
    rw [Matrix.mulVec_add]
    exact AddSubgroup.add_mem _ hy hz
  | neg y _ hy =>
    rw [Matrix.mulVec_neg]
    exact AddSubgroup.neg_mem _ hy
