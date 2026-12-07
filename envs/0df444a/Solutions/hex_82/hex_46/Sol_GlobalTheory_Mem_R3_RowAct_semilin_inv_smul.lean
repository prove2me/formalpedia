-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowAct.semilin_inv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:07.648459+00:00
-- url     : https://prove2.me/submissions/9f38e248-96f1-4ec6-8a3e-29b51fd14469

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagRTup
import Definitions.hex_69.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedRowLatticesFlagLevelRightTranslationStatement
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
import Definitions.hex_fe.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormsFiniteGroupActionEqFlagLevelRightTransla
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowAct
namespace GlobalTheory.Mem.R3.RowAct
theorem _root_.solution {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    {σ : K →+* ℂ} (m : V →ₛₗ[σ] W) (k : K) (c : ℂˣ) (hk : σ k = c) (x : V) :
    m x = ((c⁻¹ : ℂˣ) : ℂ) • m (k • x) := by
  rw [LinearMap.map_smulₛₗ, hk, smul_smul, Units.inv_mul, one_smul]
end GlobalTheory.Mem.R3.RowAct
