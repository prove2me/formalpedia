-- Prove2me | solution 1 for GlobalTheory.RowTieRead.rowChain_intertwiner_top_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:39.932808+00:00
-- url     : https://prove2.me/submissions/602f8677-4a51-4429-a114-b9dcf3fad649

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakCompatibilityOfRealRowSideAdelicChain
import Theorems.hex_b7.hex_c7.Thm_GlobalTheory_RowTieRead_ioOK
import Theorems.hex_64.hex_35.Thm_GlobalTheory_RowTieRead_eW_succ_eq
import Theorems.hex_d6.hex_a3.Thm_GlobalTheory_RowTieRead_weightedInner_eq
import Theorems.hex_5d.hex_c6.Thm_GlobalTheory_RowTieRead_eXW_incl
import Theorems.hex_7e.hex_da.Thm_GlobalTheory_RowTieRead_ioX_coe
import Theorems.hex_22.hex_53.Thm_GlobalTheory_RowTieRead_rhs_gen
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (h2 : 1 < D.R.m) (x : D.what₂.Mult μ (D.R.m - 1))
    (y' : D.what₂.Mult μ D.R.m) :
    ⟪x, D.what₂.io μ (D.R.m - 1) (cast (congrArg (D.what₂.Mult μ) (by omega : D.R.m = D.R.m - 1 + 1)) y')⟫_ℂ =
      (cW F (D.R.m - 1) : ℂ) * ipT (R.MY (D.R.m - 1))
      (nuW R F (tupT μ) (D.R.m - 1)) (fdW R (tupT μ) (D.R.m - 1))
      (R.ioX (tupT μ) (eXW R F tupT hm hTop I μ hμ y')).1 (eW R F tupT hm hTop I μ hμ (D.R.m - 1) x).1 := by
  have h1m : 1 ≤ D.R.m - 1 := by omega
  refine (hRS.ioTop (by omega) μ hμ (ioOK R F tupT hm hTop hC true μ) x y').trans
    ((congrArg ((toChainReal R F tupT hm hTop).ipP true μ (D.R.m - 1) (I.jM μ hμ (D.R.m - 1) h1m le_rfl x).1)
      (ioX_coe R F tupT hm hTop true μ _)).trans ((weightedInner_eq R F tupT hm hTop μ (D.R.m - 1) _ _).trans
        (Eq.trans ?_ (rhs_gen R F (tupT μ) (D.R.m - 1) h1m _ _).symm)))
  exact congrArg₂ (fun a b => (((RealDat.nP F true)⁻¹ : ℝ) : ℂ) *
      ipMT (R.MY (D.R.m - 1)) (R.νY (tupT μ) (D.R.m - 1)) (R.fdY (tupT μ) (D.R.m - 1)) a b)
    (congrArg Subtype.val (eW_succ_eq R F tupT hm hTop I μ hμ (D.R.m - 1) h1m le_rfl x)).symm
    (congrArg (fun z => (R.ioX (tupT μ) z).1) (eXW_incl R F tupT hm hTop I μ hμ y')).symm
end GlobalTheory.RowTieRead
