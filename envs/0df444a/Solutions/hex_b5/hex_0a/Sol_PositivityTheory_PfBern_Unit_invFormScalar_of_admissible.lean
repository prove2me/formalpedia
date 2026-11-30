-- Prove2me | solution 1 for PositivityTheory.PfBern.Unit.invFormScalar_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:57:55.131117+00:00
-- url     : https://prove2.me/submissions/15ec2dcc-2207-4d4c-a8e7-7a5d97a84515

import Mathlib
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_0c.hex_2f.Thm_GroundTheory_Automorphic_hasBasis_nhds_one_compactOpenSubgroup
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors
import Theorems.hex_30.hex_f2.Thm_GroundTheory_Automorphic_sub_fixedProj_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open GroundTheory.Automorphic
namespace PositivityTheory.PfBern.Unit
section General
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
private theorem eigen_lemma (W : Submodule ℂ V) [FiniteDimensional ℂ W] [Nontrivial W] (B B₀ : Sesq V)
    (hpos : ∀ v, v ≠ 0 → 0 < (B₀ v v).re) :
    ∃ c : ℂ, ∃ x : V, x ∈ W ∧ x ≠ 0 ∧ ∀ y ∈ W, B x y = c * B₀ x y := by
  let b := Module.finBasis ℂ W
  let L0 : W →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    { toFun := fun x j => B₀ (x : V) (b j : V)
      map_add' := by
        intro x y
        ext j
        simp
      map_smul' := by
        intro c x
        ext j
        simp }
  let L : W →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    { toFun := fun x j => B (x : V) (b j : V)
      map_add' := by
        intro x y
        ext j
        simp
      map_smul' := by
        intro c x
        ext j
        simp }
  have hext : ∀ (C : Sesq V) (c : ℂ) (x : V), (∀ j, C x (b j : V) = c * B₀ x (b j : V)) →
      ∀ y ∈ W, C x y = c * B₀ x y := by
    intro C c x h y hy
    have key : (C x).comp W.subtype = c • ((B₀ x).comp W.subtype) := by
      apply b.ext
      intro j
      simp [h j]
    have := LinearMap.congr_fun key ⟨y, hy⟩
    simpa using this
  have hinj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ∀ j, B₀ (x : V) (b j : V) = 0 * B₀ (x : V) (b j : V) := by
      intro j
      have := congrFun hx j
      simpa [L0] using this
    have hxx := hext B₀ 0 x h0 x x.2
    by_contra hne
    have hx0 : (x : V) ≠ 0 := by simpa using hne
    have := hpos _ hx0
    rw [hxx] at this
    simp at this
  let E := L0.linearEquivOfInjective hinj (by simp)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (E.symm.toLinearMap ∘ₗ L)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨c, x, x.2, ?_, ?_⟩
  · simpa using hx.2
  · apply hext B c x
    intro j
    have h1 := hx.apply_eq_smul
    have h2 : L x = E (c • x) := by
      rw [← h1]
      simp
    have h3 := congrFun h2 j
    simpa [E, L, L0, LinearMap.linearEquivOfInjective_apply] using h3
end General
section GeneralLinearIntegers
end GeneralLinearIntegers
end PositivityTheory.PfBern.Unit
end
end

set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.PfBern.Unit
theorem _root_.solution [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (ρ : Representation ℂ G V) (hadm : GroundTheory.Automorphic.IsAdmissible ρ) [ρ.IsIrreducible]
    (B₀ : Sesq V) (hpos : ∀ v, v ≠ 0 → 0 < (B₀ v v).re) (hinv : ∀ g v w, B₀ (ρ g v) (ρ g w) = B₀ v w) :
    InvFormScalar ρ B₀ := by
  intro B hB
  obtain ⟨v0, hv0⟩ := exists_ne_zero_of_isIrreducible (ρ := ρ)
  obtain ⟨K, hKc, hKle⟩ := hasBasis_nhds_one_compactOpenSubgroup.mem_iff.1
    ((hadm.1 v0).mem_nhds (stabilizerOf ρ v0).one_mem)
  have hKo : IsOpen ((K : Subgroup G) : Set G) := K.isOpen
  haveI : FiniteDimensional ℂ (fixedVectors ρ (K : Subgroup G)) := hadm.2 _ hKc hKo
  have hv0W : v0 ∈ fixedVectors ρ (K : Subgroup G) := mem_fixedVectors.2 (fun k hk => hKle hk)
  haveI : Nontrivial (fixedVectors ρ (K : Subgroup G)) :=
    ⟨⟨⟨v0, hv0W⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, x0, hx0W, hx0, hxy⟩ := eigen_lemma (fixedVectors ρ (K : Subgroup G)) B B₀ hpos
  refine ⟨c, ?_⟩
  have hB'inv : ∀ g v w, (B - c • B₀) (ρ g v) (ρ g w) = (B - c • B₀) v w := by
    intro g v w
    simp [hB, hinv]
  have hW0 : ∀ y ∈ fixedVectors ρ (K : Subgroup G), (B - c • B₀) x0 y = 0 := by
    intro y hy
    simp [hxy y hy]
  have hall : ∀ y, (B - c • B₀) x0 y = 0 := by
    intro y
    have hker : coinvariantsKer ρ (K : Subgroup G) ≤ LinearMap.ker ((B - c • B₀) x0) := by
      apply Submodule.span_le.2
      rintro _ ⟨⟨k, v⟩, rfl⟩
      have hk : ρ (k : G) x0 = x0 := (mem_fixedVectors.1 hx0W) k k.2
      have e := hB'inv k x0 v
      rw [hk] at e
      change (B - c • B₀) x0 (ρ (k : G) v - v) = 0
      rw [map_sub, e, sub_self]
    have h1 := hker (sub_fixedProj_mem hadm.1 hKc hKo y)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
    rw [h1]
    exact hW0 _ (fixedProj ρ hadm.1 hKc hKo y).2
  let U : Subrepresentation ρ := ⟨LinearMap.ker (B - c • B₀), by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext w
    have hw : ρ g (ρ g⁻¹ w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [LinearMap.zero_apply, ← hw, hB'inv, hv, LinearMap.zero_apply]⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top U with h | h
  · exfalso
    have hmem : x0 ∈ U.toSubmodule := LinearMap.mem_ker.2 (LinearMap.ext hall)
    rw [h] at hmem
    exact hx0 ((Submodule.mem_bot ℂ).1 hmem)
  · have hmem : ∀ v, v ∈ U.toSubmodule := by
      intro v
      rw [h]
      exact Submodule.mem_top
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    have h2 := LinearMap.congr_fun (LinearMap.mem_ker.1 (hmem v)) w
    simpa [sub_eq_zero] using h2
end PositivityTheory.PfBern.Unit
