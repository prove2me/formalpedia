-- Prove2me | solution 2 for GlobalTheory.RowTieRead.io_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:07.949242+00:00
-- url     : https://prove2.me/submissions/7a619d83-f8f4-47af-b8d2-adbc4a1fe97e

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_bb.hex_c6.Thm_GlobalTheory_RowTieRead_inner_io_zero
import Theorems.hex_ee.hex_da.Thm_GlobalTheory_RowTieRead_inner_io_succ
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.RecTie
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RowTieRead
open GlobalTheory.HilbertLevels
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
variable (I : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true)
variable {n : ℕ} {bs : OrthonormalBasis (Fin n) ℂ D.what₂.EE} {ty : Fin n → D.what₂.FT}
namespace GlobalTheory.RowTieRead
theorem _root_.solution (hC : R.IsChain)
    (hRS : RowSideReal (RowSide.sharp D) (toChainReal R F tupT hm hTop) true I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (j : ℕ) (hj : j + 1 < D.R.m) (x : D.what₂.Mult μ j) (y : D.what₂.Mult μ (j + 1)) :
    ⟪x, D.what₂.io μ j y⟫_ℂ = (cW F j : ℂ) * ipT (R.MY j) (nuW R F (tupT μ) j) (fdW R (tupT μ) j)
      (R.ioY (tupT μ) j (eW R F tupT hm hTop I μ hμ (j + 1) y)).1 (eW R F tupT hm hTop I μ hμ j x).1 := by
  cases j with
  | zero => exact inner_io_zero R F tupT hm hTop I hC hRS μ hμ hj x y
  | succ j => exact inner_io_succ R F tupT hm hTop I hC hRS μ hμ j hj x y
end GlobalTheory.RowTieRead
