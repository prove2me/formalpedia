-- Prove2me | solution 1 for GlobalTheory.TopFlip.VacRouteBig.isLatticeVacuum_externalProduct_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:54:24.102385+00:00
-- url     : https://prove2.me/submissions/440b96ad-900f-4b3d-97ca-a7872c0dd064

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_bb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumValueAlgebraicCongruence
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenberg
import Definitions.hex_26.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorNegHermitianSpaceConjMonomial
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_69.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitVacuumEqSmulArrowVacuaProduct
import Theorems.hex_73.hex_f3.Thm_GlobalTheory_TopFlip_VacRouteBig_heisO_adj
import Theorems.hex_8a.hex_62.Thm_GlobalTheory_TopFlip_VacRouteBig_heisenbergOperator_externalProduct_blocks
import Theorems.hex_3a.hex_0e.Thm_GlobalTheory_TopFlip_VacRouteBig_isHalf_adjM
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fb.hex_f7.Thm_GlobalTheory_PlaceModelSum_isSplitIdem_cA
import Theorems.hex_3f.hex_00.Thm_GlobalTheory_RouteSeesaw_adjM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.VacRouteBig
open GlobalTheory.RouteSeesaw (box2 topR botR)
variable {D : D7}
namespace GlobalTheory.TopFlip.VacRouteBig
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (S A B : HSp D) {ΛA : AddSubgroup (WO (negSp S) A)}
    {ΛB : AddSubgroup (WO B S)} {Λ : AddSubgroup (WO (negSp S) (GlobalTheory.Doubling.hsum A B))}
    (hΛ : ∀ u ∈ Λ, topR (A := A) (B := B) u ∈ ΛA ∧ GlobalTheory.RouteSeesaw.adjM S B (botR (A := A) (B := B) u) ∈ ΛB)
    {φ : WO (negSp S) A → ℂ} {g : WO B S → ℂ} (hφ : IsLatVac (heisO ψ (negSp S) A) ΛA φ)
    (hg : IsLatVac (heisO ψ B S) ΛB g) :
    IsLatVac (heisO ψ (negSp S) (GlobalTheory.Doubling.hsum A B)) Λ
      (box2 (S := negSp S) (A := A) (B := B) φ fun y => g (GlobalTheory.RouteSeesaw.adjM S B y)) := by
  refine ⟨fun u hu => ?_, fun e he u hu hh => ?_⟩
  · have e1 : topR (A := A) (B := B) (2 • u) = 2 • topR (A := A) (B := B) u := rfl
    have e2 : GlobalTheory.RouteSeesaw.adjM S B (botR (A := A) (B := B) (2 • u)) =
        2 • GlobalTheory.RouteSeesaw.adjM S B (botR (A := A) (B := B) u) := by
      rw [two_nsmul, two_nsmul, ← GlobalTheory.RouteSeesaw.adjM_add]
      rfl
    rw [heisenbergOperator_externalProduct_blocks, heisO_adj, e1, e2, hφ.1 _ (hΛ u hu).1, hg.1 _ (hΛ u hu).2]
  · have h1 : IsHalf e (topR (A := A) (B := B) u) := fun a b => hh _ _
    have h2 : IsHalf e (botR (A := A) (B := B) u) := fun a b => hh _ _
    rw [heisenbergOperator_externalProduct_blocks, heisO_adj, hφ.2 e he _ (hΛ u hu).1 h1,
      hg.2 _ (GlobalTheory.PlaceModelSum.isSplitIdem_cA he) _ (hΛ u hu).2 (isHalf_adjM S B h2)]
end GlobalTheory.TopFlip.VacRouteBig
