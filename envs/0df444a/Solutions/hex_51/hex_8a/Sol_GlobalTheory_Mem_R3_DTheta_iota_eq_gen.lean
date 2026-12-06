-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.iota_eq_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:18.428032+00:00
-- url     : https://prove2.me/submissions/00e40bd2-1bcb-45be-a570-abd8c2cc8ac4

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_da.hex_af.Thm_GlobalTheory_Mem_R3_DTheta_projTie_eq_of_proj
import Theorems.hex_52.hex_17.Thm_GlobalTheory_Mem_R3_DTheta_downTo_succ_cast
import Theorems.hex_a4.hex_0b.Thm_GlobalTheory_Mem_R3_DTheta_dnFrom_zero_cast
import Theorems.hex_b8.hex_bc.Thm_GlobalTheory_Mem_R3_DTheta_mem_CCP_cast
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_ed.hex_bc.Thm_Formalism_IndefR_RecTie_ProjTie_eq_of_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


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
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution (X : RowSide D EE) (C : ChainReal D) (b : Bool) (I : RowIds X C b) {n : ℕ}
    {bs : OrthonormalBasis (Fin n) ℂ EE} {ty : Fin n → D.what₂.FT} (hR : RowSideReal X C b I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (hok : C.IoOK b μ) (hm : 0 < D.R.m)
    (hLev : ∀ k (_ : k + 1 ≤ D.R.m - 1) (y : C.CC b μ (k + 1)), (y : C.Amb (k + 1)) ∈ C.CCP b μ (k + 1) →
      ((C.ioC b μ k y : C.CC b μ k) : C.Amb k) ∈ C.CCP b μ k)
    (hLevX : ∀ y : C.CCX b μ, (y : C.AmbX) ∈ C.CCXP b μ →
      ((C.ioX b μ y : C.CC b μ (D.R.m - 1)) : C.Amb (D.R.m - 1)) ∈ C.CCP b μ (D.R.m - 1))
    (pE : C.Amb 0 → C.Amb 0)
    (hE : ∀ w : C.Amb 0, w ∈ C.CCP b μ 0 → pE w ∈ C.EEc b ∧ ∀ c ∈ C.EEc b, C.ipE b c w = C.ipE b c (pE w))
    (a : X.Amb μ) (u : C.CCX b μ) (hu : ((I.jX μ hμ ((X.multTop μ).symm a) : C.CCXP b μ) : C.AmbX) = u) :
    ((I.jE (X.iota μ a) : C.EEc b) : C.Amb 0) =
      pE ((Lift.dnFrom (C.CC b μ) (C.ioC b μ) (D.R.m - 1) (C.ioX b μ u) : C.CC b μ 0) : C.Amb 0) := by
  have huP : (u : C.AmbX) ∈ C.CCXP b μ := hu ▸ (I.jX μ hμ ((X.multTop μ).symm a)).2
  by_cases h1 : D.R.m = 1
  ·
    set z := (X.multTop μ).symm a with hz
    have hd : X.downTo μ D.R.m z = X.downTo μ 0 (X.io μ 0 (cast (congrArg (X.Mult μ) h1) z)) :=
      downTo_succ_cast X μ 0 D.R.m h1 z
    have hP := hR.io0X h1 μ hμ hok
    set x := cast (congrArg (X.Mult μ) h1) z with hx
    have hxz : cast (congrArg (X.Mult μ) h1.symm) x = z := by rw [hx]; exact cast_cast _ _ _
    have hincl : Submodule.inclusion (hR.lvlX μ hμ) (I.jX μ hμ (cast (congrArg (X.Mult μ) h1.symm) x)) = u := by
      apply Subtype.ext
      rw [hxz]
      exact hu
    have hw : cast (congrArg C.Amb (show D.R.m - 1 = 0 by omega))
        ((C.ioX b μ (Submodule.inclusion (hR.lvlX μ hμ) (I.jX μ hμ (cast (congrArg (X.Mult μ) h1.symm) x))) :
          C.CC b μ (D.R.m - 1)) : C.Amb (D.R.m - 1)) ∈ C.CCP b μ 0 := by
      rw [hincl]
      exact mem_CCP_cast C b μ _ (by omega) _ (hLevX u huP)
    have key := projTie_eq_of_proj hR.ee hP x _ (hE _ hw).1 (hE _ hw).2
    show ((I.jE ((X.multZero μ) (X.downTo μ D.R.m z)) : C.EEc b) : C.Amb 0) = _
    rw [hd]
    refine key.trans ?_
    rw [hincl, dnFrom_zero_cast C b μ (C.ioC b μ) (D.R.m - 1) (by omega)]
  · have h2 : 2 ≤ D.R.m := by omega

    have claim : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ D.R.m - 1) (z : X.Mult μ j) (y : C.CC b μ j),
        ((I.jM μ hμ j hj1 hj2 z : C.CCP b μ j) : C.Amb j) = y →
        ((I.jE (X.multZero μ (X.downTo μ j z)) : C.EEc b) : C.Amb 0) =
          pE ((Lift.dnFrom (C.CC b μ) (C.ioC b μ) j y : C.CC b μ 0) : C.Amb 0) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base =>
        intro hj2 z y hy
        have hP := hR.io0 h2 μ hμ hok
        have hincl : Submodule.inclusion (hR.lvlP μ hμ 1 le_rfl (by omega)) (I.jM μ hμ 1 le_rfl (by omega) z) = y :=
          Subtype.ext hy
        have hyP : (y : C.Amb 1) ∈ C.CCP b μ 1 := hy ▸ (I.jM μ hμ 1 le_rfl hj2 z).2
        have hw := hLev 0 (by omega) y hyP
        have key := projTie_eq_of_proj hR.ee hP z _ (hE _ (hincl ▸ hw)).1 (hE _ (hincl ▸ hw)).2
        refine key.trans ?_
        rw [hincl]
        rfl
      | succ j hj ih =>
        intro hj2 z y hy
        have hP := hR.io μ hμ hok j hj hj2
        have hincl : Submodule.inclusion (hR.lvlP μ hμ (j + 1) (by omega) hj2) (I.jM μ hμ (j + 1) (by omega) hj2 z) = y :=
          Subtype.ext hy
        have hyP : (y : C.Amb (j + 1)) ∈ C.CCP b μ (j + 1) := hy ▸ (I.jM μ hμ (j + 1) (by omega) hj2 z).2
        have hw' : ((C.ioC b μ j (Submodule.inclusion (hR.lvlP μ hμ (j + 1) (by omega) hj2)
            (I.jM μ hμ (j + 1) (by omega) hj2 z)) : C.CC b μ j) : C.Amb j) ∈ C.CCP b μ j := by
          rw [hincl]
          exact hLev j hj2 y hyP
        have key := ProjTie.eq_of_mem (hR.mult μ hμ j hj (by omega)) hP z hw'
        rw [hincl] at key
        exact ih (by omega) (X.io μ j z) (C.ioC b μ j y) key
    set z := (X.multTop μ).symm a with hz
    have hd : X.downTo μ D.R.m z = X.downTo μ (D.R.m - 1) (X.io μ (D.R.m - 1)
        (cast (congrArg (X.Mult μ) (show D.R.m = D.R.m - 1 + 1 by omega)) z)) :=
      downTo_succ_cast X μ (D.R.m - 1) D.R.m (by omega) z
    have hP := hR.ioTop h2 μ hμ hok
    have hincl : Submodule.inclusion (hR.lvlX μ hμ) (I.jX μ hμ z) = u := Subtype.ext hu
    have hw' : ((C.ioX b μ (Submodule.inclusion (hR.lvlX μ hμ) (I.jX μ hμ z)) : C.CC b μ (D.R.m - 1)) :
        C.Amb (D.R.m - 1)) ∈ C.CCP b μ (D.R.m - 1) := by
      rw [hincl]
      exact hLevX u huP
    have key := ProjTie.eq_of_mem (hR.mult μ hμ (D.R.m - 1) (by omega) le_rfl) hP z hw'
    rw [hincl] at key
    show ((I.jE ((X.multZero μ) (X.downTo μ D.R.m z)) : C.EEc b) : C.Amb 0) = _
    rw [hd]
    exact claim (D.R.m - 1) (by omega) le_rfl _ _ key
end GlobalTheory.Mem.R3.DTheta
