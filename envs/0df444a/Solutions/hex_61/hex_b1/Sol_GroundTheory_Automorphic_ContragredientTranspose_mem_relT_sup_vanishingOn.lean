-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.mem_relT_sup_vanishingOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:08:37.504722+00:00
-- url     : https://prove2.me/submissions/2154b754-760d-4d46-9472-be95fc2a300c

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_1e.hex_14.Thm_GroundTheory_Automorphic_ContragredientTranspose_exists_isClosed_diff_orbit
import Theorems.hex_b6.hex_7c.Thm_GroundTheory_Automorphic_ContragredientTranspose_comp_transposeGL_mem
import Theorems.hex_69.hex_47.Thm_GroundTheory_Automorphic_ContragredientTranspose_relT_mono
import Theorems.hex_4f.hex_c4.Thm_GroundTheory_Automorphic_ContragredientTranspose_supportedIn_le_relT_sup
import Theorems.hex_0f.hex_34.Thm_P2M_GroundTheory_Automorphic_ContragredientTranspose_transposeGL_smul__830060f4e8c6
import Theorems.hex_b0.hex_ee.Thm_GroundTheory_Automorphic_ContragredientTranspose_univ_conj_stable
import Theorems.hex_9e.hex_4b.Thm_GroundTheory_Automorphic_ContragredientTranspose_transl_mem_relT_univ
import Theorems.hex_14.hex_83.Thm_GroundTheory_Automorphic_ContragredientTranspose_comp_transposeGL_mem_relT_univ
import Theorems.hex_3b.hex_08.Thm_GroundTheory_Automorphic_ContragredientTranspose_exists_symm_conj_transposeGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_53.hex_95.Thm_GroundTheory_Automorphic_Whittaker_exists_isCompact_isOpen_between
import Theorems.hex_6a.hex_a7.Thm_GroundTheory_Automorphic_Whittaker_indicator_mul_mem
import Theorems.hex_43.hex_68.Thm_GroundTheory_Automorphic_Whittaker_isCompact_support
import Theorems.hex_41.hex_fb.Thm_GroundTheory_Automorphic_Whittaker_support_indicator_mul_subset
import Theorems.hex_19.hex_6a.Thm_GroundTheory_Automorphic_Whittaker_supportedIn_le_of_local
import Theorems.hex_a3.hex_c6.Thm_GroundTheory_Automorphic_Whittaker_supportedIn_mono
import Theorems.hex_f7.hex_d0.Thm_GroundTheory_Automorphic_Whittaker_transl_add
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_b7.hex_71.Thm_GroundTheory_Automorphic_Whittaker_transl_mem_supportedIn
import Theorems.hex_1e.hex_ce.Thm_GroundTheory_Automorphic_Whittaker_transl_mul
import Theorems.hex_bb.hex_79.Thm_GroundTheory_Automorphic_Whittaker_transl_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply


attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution {Z : Set (GL (Fin n) F)} (hZ : IsClosed Z)
    (hZinv : ∀ h : ConjAct (GL (Fin n) F), ∀ x ∈ Z, h • x ∈ Z)
    (hZτ : ∀ x, transposeGL x ∈ Z ↔ x ∈ Z) {s : Set (GL (Fin n) F)} (hs : s.Countable)
    (hcov : Z ⊆ ⋃ x ∈ s, orbit (ConjAct (GL (Fin n) F)) x) {g : GL (Fin n) F → ℂ}
    (hg : g ∈ supportedIn (univ : Set (GL (Fin n) F))) :
    g ∈ relT (univ : Set (GL (Fin n) F)) ⊔ (supportedIn univ ⊓ vanishingOn Z) := by
  classical
  set M := relT (univ : Set (GL (Fin n) F)) ⊔ (supportedIn univ ⊓ vanishingOn Z) with hMdef

  have hMt : ∀ h : ConjAct (GL (Fin n) F), ∀ f ∈ M, transl h f ∈ M := by
    intro h f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [transl_add]
    refine add_mem (le_sup_left (b := supportedIn univ ⊓ vanishingOn Z)
      (transl_mem_relT_univ h ha)) (le_sup_right (a := relT univ)
      ⟨transl_mem_supportedIn univ_conj_stable h hb.1, fun x hxZ => ?_⟩)
    rw [transl_apply]
    exact hb.2 _ (hZinv _ _ hxZ)
  have hMτ : ∀ f ∈ M, (fun x => f (transposeGL x)) ∈ M := by
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    refine add_mem (le_sup_left (b := supportedIn univ ⊓ vanishingOn Z)
      (comp_transposeGL_mem_relT_univ ha)) (le_sup_right (a := relT univ)
      ⟨comp_transposeGL_mem (fun _ => Iff.rfl) hb.1, fun x hxZ => hb.2 _ ((hZτ x).2 hxZ)⟩)

  set U := ⋃₀ {V : Set (GL (Fin n) F) | IsOpen V ∧ supportedIn V ≤ M} with hUdef
  have hUo : IsOpen U := isOpen_sUnion fun V hV => hV.1
  have hUM : supportedIn U ≤ M := supportedIn_le_of_local fun x hx => by
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 hx
    exact ⟨V, hV.1, hxV, hV.2⟩
  have hUt : ∀ h : ConjAct (GL (Fin n) F), ∀ x ∈ U, h • x ∈ U := by
    intro h x hx
    obtain ⟨V, ⟨hVo, hVM⟩, hxV⟩ := mem_sUnion.1 hx
    refine mem_sUnion.2 ⟨(fun y => h⁻¹ • y) ⁻¹' V, ⟨hVo.preimage (continuous_const_smul _),
      fun f hf => ?_⟩, by simpa using hxV⟩
    have h1 : transl h⁻¹ f ∈ supportedIn V := by
      refine ⟨(transl_mem_supportedIn univ_conj_stable h⁻¹ ⟨hf.1, subset_univ _⟩).1,
        fun y hy => ?_⟩
      have := hf.2 hy
      simpa [transl_apply] using this
    have := hMt h _ (hVM h1)
    rwa [← transl_mul, mul_inv_cancel, transl_one] at this
  have hUτ : ∀ x, transposeGL x ∈ U ↔ x ∈ U := by
    have key : ∀ x ∈ U, transposeGL x ∈ U := by
      intro x hx
      obtain ⟨V, ⟨hVo, hVM⟩, hxV⟩ := mem_sUnion.1 hx
      refine mem_sUnion.2 ⟨transposeGL ⁻¹' V, ⟨hVo.preimage continuous_transposeGL,
        fun f hf => ?_⟩, by simpa using hxV⟩
      have h1 : (fun x => f (transposeGL x)) ∈ supportedIn V := by
        refine ⟨(comp_transposeGL_mem (fun _ => Iff.rfl) ⟨hf.1, subset_univ _⟩).1,
          fun y hy => ?_⟩
        have := hf.2 hy
        simpa using this
      have := hMτ _ (hVM h1)
      simpa using this
    exact fun x => ⟨fun h => by simpa using key _ h, key x⟩

  have hsplit : ∀ j ∈ supportedIn (univ : Set (GL (Fin n) F)),
      (∀ x ∈ Z, j x ≠ 0 → x ∈ U) → j ∈ M := by
    intro j hj hjZ
    have hA : IsCompact (Z ∩ Function.support j) := (isCompact_support hj.1).inter_left hZ
    obtain ⟨B, hBc, hBo, hAB, hBU⟩ :=
      exists_isCompact_isOpen_between hA hUo (fun x hx => hjZ x hx.1 hx.2)
    have hBcl : IsClopen B := ⟨hBc.isClosed, hBo⟩
    have e : j = (fun x => B.indicator 1 x * j x) + (fun x => Bᶜ.indicator 1 x * j x) := by
      funext x
      by_cases hx : x ∈ B <;> simp [hx]
    rw [e]
    refine M.add_mem (hUM ⟨(indicator_mul_mem hBcl hj).1,
      fun x hx => hBU (support_indicator_mul_subset hx).1⟩) ?_
    refine le_sup_right (a := relT univ) ⟨indicator_mul_mem hBcl.compl hj, fun x hxZ => ?_⟩
    by_cases hxB : x ∈ B
    · simp [hxB]
    · have : j x = 0 := by
        by_contra h
        exact hxB (hAB ⟨hxZ, h⟩)
      simp [this]

  by_cases hZ' : (Z \ U).Nonempty
  · exfalso
    have hZ'c : IsClosed (Z \ U) := hZ.sdiff hUo
    have hZ'inv : ∀ h : ConjAct (GL (Fin n) F), ∀ x ∈ Z \ U, h • x ∈ Z \ U := by
      rintro h x ⟨hxZ, hxU⟩
      refine ⟨hZinv h x hxZ, fun hU' => hxU ?_⟩
      have := hUt h⁻¹ _ hU'
      rwa [inv_smul_smul] at this
    have hZ'τ : ∀ x, transposeGL x ∈ Z \ U ↔ x ∈ Z \ U := fun x => by
      simp only [Set.mem_sdiff, hZτ, hUτ]
    obtain ⟨x₀, hx₀, hcl⟩ := exists_isClosed_diff_orbit hZ'c hZ' hZ'inv hs
      (Set.sdiff_subset.trans hcov)
    set O := orbit (ConjAct (GL (Fin n) F)) x₀ with hOdef
    have hOZ' : O ⊆ Z \ U := by
      rintro _ ⟨h, rfl⟩
      exact hZ'inv h x₀ hx₀
    obtain ⟨S, hS, hSx⟩ := exists_symm_conj_transposeGL x₀
    have hOτ : ∀ x ∈ O, transposeGL x ∈ O := by
      rintro _ ⟨h, rfl⟩
      refine ⟨thetaC h * ConjAct.toConjAct S, ?_⟩
      show (thetaC h * ConjAct.toConjAct S) • x₀ = transposeGL (h • x₀)
      rw [transposeGL_smul', mul_smul, ConjAct.toConjAct_smul, hSx]
    set U' := ((Z \ U) \ O)ᶜ with hU'def
    have hU'o : IsOpen U' := hcl.isOpen_compl
    have hU'inv : ∀ h : ConjAct (GL (Fin n) F), ∀ x ∈ U', h • x ∈ U' := by
      intro h x hx hhx
      apply hx
      refine ⟨?_, fun hxO => hhx.2 (mem_orbit_of_mem_orbit h hxO)⟩
      have := hZ'inv h⁻¹ _ hhx.1
      rwa [inv_smul_smul] at this
    have hU'τ : ∀ x, transposeGL x ∈ U' ↔ x ∈ U' := by
      intro x
      simp only [hU'def, mem_compl_iff, Set.mem_sdiff, hZ'τ, not_and, not_not]
      constructor
      · intro h hx
        have := hOτ _ (h hx)
        rwa [transposeGL_transposeGL] at this
      · intro h hx
        exact hOτ _ (h hx)
    have hU'O : U' ∩ (Z \ U) = O := by
      ext x
      simp only [hU'def, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ => h1 h2, fun hx => ⟨fun _ => hx, hOZ' hx⟩⟩
    have horb := supportedIn_le_relT_sup hU'o hZ'c hU'O hU'inv hU'τ hS hSx
    have hgood : supportedIn U' ≤ M := by
      refine horb.trans (sup_le (le_sup_left.trans' (relT_mono (subset_univ _))) ?_)
      rintro j ⟨hj, hjv⟩
      refine hsplit j (supportedIn_mono (subset_univ _) hj) fun x hxZ hjx => ?_
      by_contra hxU
      exact hjx (hjv x ⟨hxZ, hxU⟩)
    have hx₀U' : x₀ ∈ U' := fun h => h.2 (mem_orbit_self x₀)
    exact hx₀.2 (mem_sUnion.2 ⟨U', ⟨hU'o, hgood⟩, hx₀U'⟩)
  · refine hsplit g hg fun x hxZ _ => ?_
    by_contra hxU
    exact hZ' ⟨x, hxZ, hxU⟩
end GroundTheory.Automorphic.ContragredientTranspose
