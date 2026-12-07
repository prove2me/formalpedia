-- Prove2me | solution 1 for UpperTheory.V.Pa.Lev.OpP.nilPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:41.861495+00:00
-- url     : https://prove2.me/submissions/2e269701-efff-4efb-a373-5e71a69f68e2

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_c8.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PsModule
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_PsLinSmall
import Definitions.hex_81.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_SpLocIdem
import Definitions.hex_ba.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_FreeSummand
import Definitions.hex_d7.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilMapMem
import Definitions.hex_6b.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ChiApi
import Definitions.hex_2a.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_PairMap
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_8e.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_OpParts
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_f7.hex_c7.Thm_UpperTheory_V_AlgebraTools_exists_idem_topNil
import Theorems.hex_f0.hex_e7.Thm_UpperTheory_V_AlgebraTools_mem_topNil
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_a9.hex_be.Thm_UpperTheory_V_Hi_GlAx_Bd_mono
import Theorems.hex_51.hex_18.Thm_UpperTheory_V_Pa_Lev_psModule
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Lev UpperTheory.V.Pa.Lev.OpP
namespace UpperTheory.V.Pa.Lev.OpP
theorem _root_.solution {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {R M τ : Type} [CommRing R] [Algebra Λ R] [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower Λ R M]
    [Module.Finite Λ M] [Fintype τ] (T : τ → Module.End R M) (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (MvPowerSeries τ R) N) (_ : Module Λ N)
      (_ : IsScalarTower Λ (MvPowerSeries τ R) N) (i : N →ₗ[Λ] M) (pr : M →ₗ[Λ] N), (∀ x, pr (i x) = x) ∧
      (∀ a x, i ((MvPowerSeries.C a : MvPowerSeries τ R) • x) = a • i x) ∧
      (∀ s x, i ((MvPowerSeries.X s : MvPowerSeries τ R) • x) = T s (i x)) ∧
      LinearMap.range i = topNil (maximalIdeal Λ) (fun s => (T s).restrictScalars Λ) ∧
      ∀ φ : Module.End Λ M, (∀ s m, φ (T s m) = T s (φ m)) → ∀ m, i (pr (φ m)) = φ (i (pr m)) := by
  classical
  let T' : τ → Module.End Λ M := fun s => (T s).restrictScalars Λ
  have hT' : ∀ i j, Commute (T' i) (T' j) := by
    intro i j
    exact LinearMap.ext fun m => congrArg (fun g : Module.End R M => g m) (hT i j).eq
  obtain ⟨e, he, hidem, hrange⟩ := exists_idem_topNil Λ τ M T' hT'
  have hcomm : ∀ ψ : Module.End Λ M, (∀ s, Commute (T' s) ψ) → Commute e ψ := by
    intro ψ hψ
    have hle : Algebra.adjoin Λ (Set.range T') ≤ Subalgebra.centralizer Λ {ψ} := by
      apply Algebra.adjoin_le
      rintro _ ⟨s, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      exact (hψ s).eq.symm
    have hmem := hle he
    rw [Subalgebra.mem_centralizer_iff] at hmem
    exact (hmem ψ rfl).symm
  have heR : ∀ (r : R) (m : M), e (r • m) = r • e m := by
    intro r m
    have h := hcomm ((r • (LinearMap.id : M →ₗ[R] M)).restrictScalars Λ) (fun s => by
      refine LinearMap.ext fun x => ?_
      show T s (r • x) = r • T s x
      exact map_smul _ _ _)
    exact congrArg (fun g : Module.End Λ M => g m) h.eq
  have heT : ∀ s m, e (T s m) = T s (e m) := by
    intro s m
    exact congrArg (fun g : Module.End Λ M => g m) (hcomm (T' s) (fun s' => hT' s' s)).eq
  have hee : ∀ m, e (e m) = e m := fun m => congrArg (fun g : Module.End Λ M => g m) hidem.eq
  let Ns : Submodule R M :=
    { carrier := {m | e m = m}
      add_mem' := by
        intro a b ha hb
        show e (a + b) = a + b
        rw [map_add, show e a = a from ha, show e b = b from hb]
      zero_mem' := by
        show e 0 = 0
        exact map_zero e
      smul_mem' := by
        intro r m hm
        show e (r • m) = r • m
        rw [heR, show e m = m from hm] }
  haveI : IsNoetherian Λ M := isNoetherian_of_isNoetherianRing_of_finite Λ M
  haveI hfin : Module.Finite Λ Ns := by
    haveI := isNoetherian_submodule' (Ns.restrictScalars Λ)
    exact inferInstanceAs (Module.Finite Λ (Ns.restrictScalars Λ))
  let Tn : τ → Module.End R Ns := fun s =>
    { toFun := fun x => ⟨T s x, show e (T s x) = T s x by rw [heT, show e x = x from x.2]⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun r a => Subtype.ext (map_smul _ _ _) }
  have hTn : ∀ i j, Commute (Tn i) (Tn j) := by
    intro i j
    exact LinearMap.ext fun x => Subtype.ext (congrArg (fun g : Module.End R M => g x) (hT i j).eq)
  let pr : M →ₗ[Λ] Ns :=
    { toFun := fun m => ⟨e m, hee m⟩
      map_add' := fun a b => Subtype.ext (map_add e a b)
      map_smul' := fun c m => Subtype.ext (e.map_smul c m) }
  let i : Ns →ₗ[Λ] M :=
    { toFun := fun x => (x : M)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpowN : ∀ s (r : ℕ) (x : Ns), (((Tn s).restrictScalars Λ ^ r) x : M) = (T' s ^ r) (x : M) := by
    intro s r
    induction r with
    | zero => intro x; rfl
    | succ r ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  have htop : (topNil (maximalIdeal Λ) fun s => (Tn s).restrictScalars Λ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_topNil]
    intro s k
    have hx : (x : M) ∈ topNil (maximalIdeal Λ) T' := by
      rw [← hrange]
      exact ⟨x, x.2⟩
    rw [mem_topNil] at hx
    refine (hx s k).mono fun r hr => ?_
    have hmap : (maximalIdeal Λ ^ k • ⊤ : Submodule Λ M).map pr ≤ maximalIdeal Λ ^ k • ⊤ := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    have hin := hmap ⟨_, hr, rfl⟩
    have heq : pr ((T' s ^ r) (x : M)) = ((Tn s).restrictScalars Λ ^ r) x := by
      apply Subtype.ext
      show e ((T' s ^ r) (x : M)) = _
      rw [← hpowN]
      exact (((Tn s).restrictScalars Λ ^ r) x).2
    rw [heq] at hin
    exact hin
  obtain ⟨act, hact⟩ := psModule Λ R Ns τ Tn hTn htop
  letI modP : Module (MvPowerSeries τ R) Ns := Module.compHom Ns act.toRingHom
  haveI tow : IsScalarTower Λ (MvPowerSeries τ R) Ns := by
    refine ⟨fun c f x => ?_⟩
    show act (c • f) x = c • act f x
    rw [← algebraMap_smul R c f, map_smul, LinearMap.smul_apply, algebraMap_smul]
  refine ⟨Ns, inferInstance, modP, inferInstance, tow, i, pr, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext x.2
  · intro a x
    show ((act (MvPowerSeries.C a) x : Ns) : M) = a • (x : M)
    have hCa : (MvPowerSeries.C a : MvPowerSeries τ R) = algebraMap R (MvPowerSeries τ R) a := by
      rw [MvPowerSeries.algebraMap_apply]
      rfl
    rw [hCa, act.commutes, Module.algebraMap_end_apply]
    rfl
  · intro s x
    show ((act (MvPowerSeries.X s) x : Ns) : M) = T s x
    rw [hact s]
    rfl
  · show LinearMap.range i = topNil (maximalIdeal Λ) T'
    rw [← hrange]
    ext m
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2⟩
    · rintro ⟨y, rfl⟩
      exact ⟨pr y, rfl⟩
  · intro φ hφ m
    have h := hcomm φ (fun s => LinearMap.ext fun x => (hφ s x).symm)
    exact congrArg (fun g : Module.End Λ M => g m) h.eq
end UpperTheory.V.Pa.Lev.OpP
