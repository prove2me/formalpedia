-- Prove2me | solution 1 for GlobalTheory.RowTieRead.inner_io_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:44.926688+00:00
-- url     : https://prove2.me/submissions/4c8fe620-ceb8-437f-b05b-99b29f6cec91

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_f3.hex_53.Thm_GlobalTheory_RowTieRead_L0
import Theorems.hex_39.hex_11.Thm_GlobalTheory_RowTieRead_eW_incl
import Theorems.hex_c4.hex_12.Thm_GlobalTheory_RowTieRead_eW_zero_coe
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_RowTieRead_ioOK
import Theorems.hex_27.hex_e7.Thm_GlobalTheory_RowTieRead_ipT_eq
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
theorem solution (hC : R.IsChain)
    (hRS : RowSideReal (RowSide.sharp D) (toChainReal R F tupT hm hTop) true I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (hj : 0 + 1 < D.R.m) (x : D.what₂.Mult μ 0) (y : D.what₂.Mult μ 1) :
    ⟪x, D.what₂.io μ 0 y⟫_ℂ = (cW F 0 : ℂ) * ipT (R.MY 0) (nuW R F (tupT μ) 0) (fdW R (tupT μ) 0)
      (R.ioY (tupT μ) 0 (eW R F tupT hm hTop I μ hμ 1 y)).1 (eW R F tupT hm hTop I μ hμ 0 x).1 := by
  have h1 : ((cW F 0 : ℝ) : ℂ) = 1 := by simp [cW]
  rw [eW_incl R F tupT hm hTop I μ hμ 1 le_rfl (by omega) y, ipT_eq, h1, one_mul,
    ← LinearIsometryEquiv.inner_map_map (D.what₂.multZero μ)]
  exact (hRS.io0 (by omega) μ hμ (ioOK R F tupT hm hTop hC true μ) (D.what₂.multZero μ x) y).trans
    ((L0 R F tupT hm hTop μ hj _ _).trans (congrArg (fun a => ipMT (R.MY 0) (nuW R F (tupT μ) 0) (fdW R (tupT μ) 0) a _)
      (eW_zero_coe R F tupT hm hTop I μ hμ x).symm))
