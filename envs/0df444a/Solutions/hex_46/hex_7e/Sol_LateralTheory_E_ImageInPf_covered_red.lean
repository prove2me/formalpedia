-- Prove2me | solution 1 for LateralTheory.E.ImageInPf.covered_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:35:58.421784+00:00
-- url     : https://prove2.me/submissions/51468c81-7982-4968-bd6d-caa5cc54f252

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
import Theorems.hex_71.hex_1e.Thm_P2M_LateralTheory_E_ImageInPf_range_image__red_c81301c9349a
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf
namespace LateralTheory.E.ImageInPf
theorem _root_.solution {S X₁ : Scheme.{0}} [IsReduced X₁] (p₁ : X₁ ⟶ S)
  (n : ℕ) (U : Fin n → X₁.Opens) (Pj : Fin n → Scheme.{0}) (qj : ∀ j, Pj j ⟶ S) (W : ∀ j, (Pj j).Opens)
    (e : ∀ j, (U j).toScheme ⟶ (W j).toScheme) (P : Scheme.{0}) (q : P ⟶ S) (π : ∀ j, P ⟶ Pj j)
    (hcov : ∀ x : X₁, ∃ j, x ∈ U j) (hsep : ∀ j, IsSeparated (qj j))
    (hc : ∀ j, e j ≫ (W j).ι ≫ qj j = (U j).ι ≫ p₁) (hπ : ∀ j, π j ≫ qj j = q)
    (V : X₁.Opens) (hV : ∀ j, V ≤ U j) (γ : V.toScheme ⟶ pullback p₁ q)
    (hγ1 : γ ≫ pullback.fst p₁ q = V.ι)
    (hγ2 : ∀ j, γ ≫ pullback.snd p₁ q ≫ π j = X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι) :
      Set.range (γ.imageι ≫ pullback.snd p₁ q) ⊆ ⋃ j, ((π j ⁻¹ᵁ W j : P.Opens) : Set P) := by
  rintro _ ⟨y, rfl⟩
  have hz : γ.imageι y ∈ closure (Set.range γ) := range_imageι_red γ ⟨y, rfl⟩
  obtain ⟨j, hj⟩ := hcov (pullback.fst p₁ q (γ.imageι y))
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  set z := γ.imageι y
  let O : (pullback p₁ q).Opens := pullback.fst p₁ q ⁻¹ᵁ U j
  have hcomm : ((pullback.fst p₁ q ∣_ U j) ≫ e j ≫ (W j).ι) ≫ qj j = (O.ι ≫ pullback.snd p₁ q ≫ π j) ≫ qj j := by
    simp only [Category.assoc, hc j, hπ j, morphismRestrict_ι_assoc, pullback.condition]
    rfl
  let f : O.toScheme ⟶ pullback (qj j) (qj j) := pullback.lift _ _ hcomm
  have hD : IsClosed (Set.range (pullback.diagonal (qj j))) :=
    (pullback.diagonal (qj j)).isClosedEmbedding.isClosed_range
  have hrange : Set.range γ ⊆ Set.range O.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    show pullback.fst p₁ q (γ v) ∈ U j
    rw [← Scheme.Hom.comp_apply, hγ1]
    exact hV j v.2
  let γO : V.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι γ hrange
  have hγO : γO ≫ O.ι = γ := IsOpenImmersion.lift_fac _ _ _
  have hfac : γO ≫ f = (X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι) ≫ pullback.diagonal (qj j) := by
    apply pullback.hom_ext
    · simp only [f, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
      have h1 : γO ≫ (pullback.fst p₁ q ∣_ U j) = X₁.homOfLE (hV j) := by
        rw [← cancel_mono (U j).ι, Category.assoc, morphismRestrict_ι, reassoc_of% hγO, hγ1,
          Scheme.homOfLE_ι]
      rw [reassoc_of% h1]
    · simp only [f, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
      rw [← hγ2 j, ← hγO, Category.assoc]
  obtain ⟨zO, hzO⟩ : z ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact hj
  have hcl : zO ∈ closure (O.ι ⁻¹' Set.range γ) := by
    rw [← O.ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage O.ι.continuous]
    show O.ι zO ∈ closure (Set.range γ)
    rw [hzO]; exact hz
  have hsub : O.ι ⁻¹' Set.range γ ⊆ f ⁻¹' Set.range (pullback.diagonal (qj j)) := by
    rintro w ⟨v, hv⟩
    have hw : w = γO v := O.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hγO, hv])
    refine ⟨(X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι) v, ?_⟩
    rw [hw, ← Scheme.Hom.comp_apply, ← hfac, Scheme.Hom.comp_apply]
  obtain ⟨p, hp⟩ := closure_minimal hsub (hD.preimage f.continuous) hcl
  have e1 : (f ≫ pullback.fst _ _) zO = p := by
    rw [Scheme.Hom.comp_apply, ← hp, ← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl
  have e2 : (f ≫ pullback.snd _ _) zO = p := by
    rw [Scheme.Hom.comp_apply, ← hp, ← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl
  simp only [f, pullback.lift_fst, pullback.lift_snd] at e1 e2
  show π j (pullback.snd p₁ q z) ∈ W j
  have : π j (pullback.snd p₁ q z) = p := by
    rw [← e2, ← hzO]; simp only [Scheme.Hom.comp_apply]
  rw [this, ← e1]
  simp only [Scheme.Hom.comp_apply]
  have hmem : ∀ a : (W j).toScheme, (W j).ι a ∈ W j := fun a => by
    exact (Scheme.Opens.range_ι (W j)).le ⟨a, rfl⟩
  exact hmem _
end LateralTheory.E.ImageInPf
