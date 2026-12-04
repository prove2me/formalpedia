-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecKernel.nonempty_equiv_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:28:49.545154+00:00
-- url     : https://prove2.me/submissions/dfd04a55-a916-4aa8-afeb-9624213e6e29

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechLBExactAtOfDimLt
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Theorems.hex_e9.hex_d7.Thm_GlobalTheory_KernelYoneda_nonempty_equiv
import Theorems.hex_c1.hex_63.Thm_GlobalTheory_KernelYoneda_nonempty_dual_equiv
import Theorems.hex_4c.hex_c0.Thm_GlobalTheory_AbLaw_SecKernel_computes_perf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_AbLaw_SecKernel_Computes_nonempty_equiv
import Theorems.hex_d1.hex_66.Thm_GlobalTheory_AbLaw_SecKernel_computes_of_model
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecKernel
open GlobalTheory.KernelYoneda TensorProduct
variable {A : Type} [CommRing A] {X : Scheme.{0}}
variable {f : X ⟶ Spec (CommRingCat.of A)} {M : LB X}
namespace GlobalTheory.AbLaw.SecKernel
theorem _root_.solution {κ : Type} [LinearOrder κ] [Fintype κ] {D : κ → X.Opens}
    {K : CochainComplex (ModuleCat.{0} A) ℕ} (φ : K ⟶ cechLB f M D) (hM : M.IsLB) (hc : ⨆ i, D i = ⊤)
    (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i))
    (hq : ∀ (R : Type) [CommRing R] [Algebra A R], QuasiIso
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap A R)).mapHomologicalComplex _).map φ))
    (hK : ∀ i, Module.Free A (K.X i) ∧ Module.Finite A (K.X i)) (P : Perf f M) :
    Nonempty ((Module.Dual A (K.X 0) ⧸ LinearMap.range (K.d 0 1).hom.dualMap) ≃ₗ[A] Coker P.D₀) := by
  haveI := fun p => (hK p).1
  haveI := fun p => (hK p).2
  let b₀ := (Module.Free.chooseBasis A (K.X 0)).reindex (Fintype.equivFin _)
  let b₁ := (Module.Free.chooseBasis A (K.X 1)).reindex (Fintype.equivFin _)
  let V : P.I × κ → X.Opens := fun q => P.W q.1 ⊓ ((⨅ i ∈ ({q.2} : Finset κ), D i) ⊓ M.U (P.ch q.1))
  have h₁ := (computes_perf P).refine V Prod.fst
    fun _ => inf_le_left
  have h₂ := (computes_of_model φ hM hc hD hq b₀ b₁).refine V (fun q => (q.2, P.ch q.1))
    fun _ => inf_le_right
  obtain ⟨e₁⟩ := nonempty_dual_equiv b₀ b₁ (K.d 0 1).hom
  refine (Computes.nonempty_equiv (fun x => ?_) h₁ h₂).map e₁.trans
  · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hc.ge (Set.mem_univ x))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (P.cover.ge (Set.mem_univ x))
    refine ⟨(j, i), hj, ?_, P.le j hj⟩
    rw [Finset.iInf_singleton]
    exact hi
end GlobalTheory.AbLaw.SecKernel
