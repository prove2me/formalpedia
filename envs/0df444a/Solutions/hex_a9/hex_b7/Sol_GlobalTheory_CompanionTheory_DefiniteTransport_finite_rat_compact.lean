-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DefiniteTransport.finite_rat_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:08.942473+00:00
-- url     : https://prove2.me/submissions/0e4487d2-1014-42e2-a836-27dcf90112c4

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_83.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryGroupCompactQuotient
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_exists_rat
import Theorems.hex_29.hex_e2.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_algebraMap_injective
import Theorems.hex_d1.hex_6e.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_finite_rat_coset
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_95.hex_d3.Thm_GlobalTheory_LFun_continuous_finAdEquiv_symm
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel
import Theorems.hex_75.hex_94.Thm_GlobalTheory_Mass_topGroup_fin
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.DefU.ClassFin GlobalTheory.LFun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DefiniteTransport
theorem _root_.solution (H : Matrix (Fin n) (Fin n) E) (hnd : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND (sg E) H)
    (hd : IsTotDef (sg E) H) (X : Set (GL (Fin n) (Af E))) (hX : IsCompact X) :
    {γ : GL (Fin n) E | γ ∈ UJ ((sg E : E →ₐ[Fr E] E) : E →+* E) H ∧ ratF E n γ ∈ X}.Finite := by
  haveI := GlobalTheory.Mass.topGroup_fin (sg E) H
  haveI : Module.Finite (Fr E) E := Module.Finite.of_restrictScalars_finite ℚ (Fr E) E
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField (Fr E)
  let D : Set (Af E) := ⋃ i, ⋃ j, (fun x : GL (Fin n) (Af E) => x.val i j) '' X
  have hD : IsCompact D := isCompact_iUnion fun i => isCompact_iUnion fun j =>
    hX.image ((Units.continuous_val.matrix_elem i j))
  obtain ⟨K₀, hK₀, hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (AFr E) (sg E) H hnd.2
    ((finAdEquiv (Fr E) E).symm '' D) (hD.image continuous_finAdEquiv_symm)
  have hcov := hK₀.elim_nhds_subcover
    (fun g : HH H => {t : HH H | g⁻¹ * t ∈ GlobalTheory.Mass.stdLevel (sg E) H}) fun g _ => by
      refine IsOpen.mem_nhds ((GlobalTheory.Mass.isOpen_stdLevel (sg E) H).preimage (continuous_const.mul continuous_id)) ?_
      change g⁻¹ * g ∈ GlobalTheory.Mass.stdLevel (sg E) H
      rw [inv_mul_cancel]
      exact one_mem _
  obtain ⟨s, -, hs⟩ := hcov
  have hT : ({t : HH H | t ∈ GlobalTheory.Mass.ratIn (AFr E) (sg E) H ∧ t ∈ K₀}).Finite := by
    refine (s.finite_toSet.biUnion fun g _ => finite_rat_coset H hnd hd g).subset fun t ht => ?_
    obtain ⟨g, hg, hgt⟩ := Set.mem_iUnion₂.1 (hs ht.2)
    exact Set.mem_iUnion₂.2 ⟨g, hg, ht.1, hgt⟩
  have hinj : Function.Injective (ratF E n) := fun a b hab => Units.ext (Matrix.ext fun i j =>
    algebraMap_injective E (congrArg (fun g : GL (Fin n) (Af E) => g.val i j) hab))
  refine ((hT.image (toGLH H)).preimage hinj.injOn).subset fun γ hγ => ?_
  obtain ⟨t, ht, e⟩ := exists_rat H γ hγ.1
  refine ⟨t, ⟨ht, hKe t fun i j => ?_⟩, e⟩
  refine ⟨(toGLH H t).val i j, Set.mem_iUnion₂.2 ⟨i, j, ratF E n γ, hγ.2, by rw [e]⟩, ?_⟩
  exact (finAdEquiv (Fr E) E).symm_apply_apply _
end GlobalTheory.CompanionTheory.DefiniteTransport
