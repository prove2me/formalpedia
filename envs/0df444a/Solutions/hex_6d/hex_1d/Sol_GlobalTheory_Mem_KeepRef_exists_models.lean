-- Prove2me | solution 1 for GlobalTheory.Mem.KeepRef.exists_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:10:35.908185+00:00
-- url     : https://prove2.me/submissions/decc5031-74f6-4d0c-bccc-75aa2c41f8aa

import Mathlib
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoPOfIsIoWAt
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_Mem_KeepRef_realDatum_isUpdate_first_models
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_63.hex_87.Thm_Formalism_IndefR_Links_models_args
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_17.hex_20.Thm_GlobalTheory_ThetaSchur_schur
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KeepRef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 400000
namespace GlobalTheory.Mem.KeepRef
theorem _root_.solution (hI : Inputs D) (hX : IdemClass A) {F : Face D A} (hL : LiftsAt D A Ks F) (R : RealDat D A Ks) (h : R.Pre0 F) :
    ∃ HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV, ∀ R2 : RealDat D A Ks,
      R2 = updM R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV R.ωP R.vP (fun _ _ => 0) (fun _ _ => 0) →
        R2.models_HX ∧ R2.models_HV ∧ R2.models_HE ∧ R2.models_gE ∧ R2.models_jX ∧ R2.models_jV ∧ R2.models_νY ∧ R2.models_νY' ∧
          R2.models_ν0 ∧ R2.models_νX ∧ R2.models_νV := by
  ((have x_mx := (models_args hI.measFD hI.measDef hI.fund hI.sp hI.lev hI.hc hI.schur hI.pet hI.sm hI.dim hI.act hX
    (IsUpd R) (realDatum_isUpdate_first_models R) R F h (Or.inl rfl) (hL R h)); obtain ⟨R1, p1, q1⟩ := x_mx))
  have m := p1.2
  have m' : R1.models_HX ∧ R1.models_HV ∧ R1.models_HE ∧ R1.models_gE ∧ R1.models_jX ∧ R1.models_jV ∧ R1.models_νY ∧ R1.models_νY' ∧
      R1.models_ν0 ∧ R1.models_νX ∧ R1.models_νV := ⟨m.HX, m.HV, m.HE, m.gE, m.jX, m.jV, m.νY, m.νY', m.ν0, m.νX, m.νV⟩
  rcases q1 with rfl | ⟨HX, HV, HE, HW, gE, gW, jX, jV, νY, fdY, ν0, fd0, νX, fdX, νV, fdV, νW, fdW, BV, rfl⟩
  · refine ⟨R1.HX, R1.HV, R1.HE, R1.gE, R1.jX, R1.jV, R1.νY, R1.fdY, R1.ν0, R1.fd0, R1.νX, R1.fdX, R1.νV, R1.fdV, ?_⟩
    rintro _ rfl
    exact (by with_unfolding_all exact (m' :))
  · refine ⟨HX, HV, HE, gE, jX, jV, νY, fdY, ν0, fd0, νX, fdX, νV, fdV, ?_⟩
    rintro _ rfl
    exact (by with_unfolding_all exact (m' :))
end GlobalTheory.Mem.KeepRef
