-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.thDn_eq_dnFrom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:08.038414+00:00
-- url     : https://prove2.me/submissions/554c4231-e2f1-4073-be68-3d164e5ad38b

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_ed.hex_90.Thm_GlobalTheory_Mem_R3_DTheta_dnFrom_val
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_Mem_R3_DTheta_ioX_val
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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000
theorem solution (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m)
    (hTop : TopMultH R) (b : Bool) (μ : D.what₂.Tup) (u : (toChainReal R F tupT hm hTop).CCX b μ)
    (y' : (R.HX (tupT μ)).H) (hu : u.1 = R.cX.toMap R.prX ((R.HX (tupT μ)).e y')) :
    (Lift.dnFrom ((toChainReal R F tupT hm hTop).CC b μ) ((toChainReal R F tupT hm hTop).ioC b μ) (D.R.m - 1)
      ((toChainReal R F tupT hm hTop).ioX b μ u)).1 = R.thDn (tupT μ) y' := by
  have hu' : u.1 ∈ LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e) := ⟨y', hu.symm⟩
  have e1 : R.thDn (tupT μ) y' = (Lift.dnFrom (R.CC (tupT μ)) (R.ioY (tupT μ)) (D.R.m - 1)
      (R.ioX (tupT μ) ((R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e).rangeRestrict y'))).1 := by
    simp only [RealDat.thDn, Lift.thetaDn, LinearMap.comp_apply, Submodule.subtype_apply]
  have e2 : (⟨u.1, hu'⟩ : LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e)) =
      (R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e).rangeRestrict y' := Subtype.ext hu
  rw [e1]
  exact dnFrom_val R F tupT hm hTop b μ (D.R.m - 1) le_rfl ((toChainReal R F tupT hm hTop).ioX b μ u)
    (R.ioX (tupT μ) ((R.cX.toMap R.prX ∘ₗ (R.HX (tupT μ)).e).rangeRestrict y'))
    ((ioX_val R F tupT hm hTop b μ u hu').trans (congrArg (fun z => (R.ioX (tupT μ) z).1) e2))
