-- Prove2me | solution 1 for GlobalTheory.FlipMatch.ChartOpp.eq_add_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:54.906739+00:00
-- url     : https://prove2.me/submissions/d22d9341-0732-4a6b-961d-be1d714f3e2d

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_3e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtWAtPlSelf
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesSplitIdempotentSum
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_10.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianActionColumnBase
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_d9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedLagrangianOppositeLagrangianChart
import Theorems.hex_ec.hex_0a.Thm_GlobalTheory_FlipMatch_ChartOpp_entry_inl
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_FlipMatch_ChartOpp_entry_inr
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.FlipMatch GlobalTheory.FlipMatch.ChartOpp
variable {K R C : Type} [Field K] {n p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d) (eA : Fin n ≃ R) (eC : Fin d ≃ C)
namespace GlobalTheory.FlipMatch.ChartOpp
theorem _root_.solution (co : Matrix R C K) (x y : Matrix (Fin n) (Fin n) K) (Z U : Matrix (Fin n) (Fin d) K)
    (P P' : Matrix (Fin p) (Fin p) K) (Q Q' : Matrix (Fin q) (Fin q) K)
    (hZ : (Z.submatrix id fun k => e (.inl k)) = 0) (hU : (U.submatrix id fun k => e (.inr k)) = 0)
    (h₁ : ∀ a k, co (eA a) (eC (e (.inl k))) = (y * (U.submatrix id fun k => e (.inl k)) * P') a k)
    (h₂ : ∀ a k, co (eA a) (eC (e (.inr k))) = (x * (Z.submatrix id fun k => e (.inr k)) * Q) a k) :
    co = reindex eA eC (x * Z * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.blk e P Q) + reindex eA eC (y * U * GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.blk e P' Q') := by
  ext r s
  obtain ⟨a, rfl⟩ := eA.surjective r
  obtain ⟨z, rfl⟩ := (e.trans eC).surjective s
  rcases z with k | k
  · rw [Equiv.trans_apply, Matrix.add_apply, entry_inl, entry_inl, h₁, hZ, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_apply, zero_add]
  · rw [Equiv.trans_apply, Matrix.add_apply, entry_inr, entry_inr, h₂, hU, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_apply, add_zero]
end GlobalTheory.FlipMatch.ChartOpp
