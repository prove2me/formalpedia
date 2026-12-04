-- Prove2me | solution 1 for GlobalTheory.GraphIntertwiner.exists_intertwiner_of_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:40:40.278193+00:00
-- url     : https://prove2.me/submissions/eb5cc832-4be3-4b68-b8a2-17dfe4fa344a

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
import Theorems.hex_a9.hex_17.Thm_GlobalTheory_GraphIntertwiner_starProjection_comm
import Theorems.hex_50.hex_f9.Thm_GlobalTheory_GraphIntertwiner_inlL_apply
import Theorems.hex_10.hex_91.Thm_GlobalTheory_GraphIntertwiner_sumL_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GraphIntertwiner
namespace GlobalTheory.GraphIntertwiner
theorem _root_.solution {n : ℕ} (G : Set (Matrix (Fin n) (Fin n) ℂ)) (h1 : 1 ∈ G)
    (hmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) (hinv : ∀ a ∈ G, ∃ b ∈ G, a * b = 1)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V))
    (hρ : IsURepOn G ρ) (hirr : IsIrredOn G ρ) (hπ : IsURepOn G π)
    (T : H →ₗ[ℂ] V) (Y₀ : Set H) (y₀ a₀ : H) (hy₀ : y₀ ∈ Y₀) (hT : T y₀ ≠ 0)
    (hco : ∀ y ∈ Y₀, ∀ g ∈ G, ⟪a₀, ρ g y⟫_ℂ = ⟪T y₀, π g (T y)⟫_ℂ) :
    ∃ B : H →L[ℂ] V, B ≠ 0 ∧ ∀ g ∈ G, ∀ x, B (ρ g x) = π g (B x) := by
  obtain ⟨⟨hρ1, hρm⟩, hρn, -⟩ := hρ
  obtain ⟨⟨hπ1, hπm⟩, hπn, -⟩ := hπ
  have hρi : ∀ g ∈ G, ∀ u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ := fun g hg =>
    (LinearMap.norm_map_iff_inner_map_map (ρ g)).1 (hρn g hg)
  have hπi : ∀ g ∈ G, ∀ u v, ⟪π g u, π g v⟫_ℂ = ⟪u, v⟫_ℂ := fun g hg =>
    (LinearMap.norm_map_iff_inner_map_map (π g)).1 (hπn g hg)
  let S : Set (WithLp 2 (H × V)) :=
    {z | ∃ g ∈ G, ∃ y ∈ Y₀, z = WithLp.toLp 2 (ρ g y, π g (T y))}
  let Γ : Submodule ℂ (WithLp 2 (H × V)) := (Submodule.span ℂ S).topologicalClosure
  have hΓc : IsClosed (Γ : Set (WithLp 2 (H × V))) := Submodule.isClosed_topologicalClosure _
  have hSΓ : ∀ z ∈ S, z ∈ Γ := fun z hz =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hz)
  have hle : ∀ K : Submodule ℂ (WithLp 2 (H × V)), IsClosed (K : Set (WithLp 2 (H × V))) →
      (∀ z ∈ S, z ∈ K) → Γ ≤ K := fun K hK hS =>
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hS) hK
  haveI : CompleteSpace Γ := hΓc.completeSpace_coe
  have hinvt : ∀ g ∈ G, ∀ v ∈ Γ, sumL (ρ g) (π g) v ∈ Γ := by
    intro g hg
    refine hle (Γ.comap (sumL (ρ g) (π g)).toLinearMap)
      (hΓc.preimage (sumL (ρ g) (π g)).continuous) ?_
    rintro z ⟨h, hh, y, hy, rfl⟩
    refine hSΓ _ ⟨g * h, hmul g hg h hh, y, hy, ?_⟩
    rw [hρm g hg h hh, hπm g hg h hh]
    rfl
  have hcomm : ∀ g ∈ G, ∀ x, Γ.starProjection (sumL (ρ g) (π g) x)
      = sumL (ρ g) (π g) (Γ.starProjection x) := by
    intro g hg x
    obtain ⟨b, hb, hgb⟩ := hinv g hg
    refine starProjection_comm Γ _ (sumL (ρ b) (π b)) ?_ ?_ (hinvt g hg) (hinvt b hb) x
    · intro u v
      simp only [sumL_apply, WithLp.prod_inner_apply, hρi g hg, hπi g hg]
    · intro v
      have e1 : ∀ w, ρ g (ρ b w) = w := fun w => by
        have := congrArg (fun f : H →L[ℂ] H => f w) (hρm g hg b hb)
        simpa [hgb, hρ1] using this.symm
      have e2 : ∀ w, π g (π b w) = w := fun w => by
        have := congrArg (fun f : V →L[ℂ] V => f w) (hπm g hg b hb)
        simpa [hgb, hπ1] using this.symm
      simp only [sumL_apply, e1, e2]
  have hy₀Γ : WithLp.toLp 2 (y₀, T y₀) ∈ Γ := hSΓ _ ⟨1, h1, y₀, hy₀, by simp [hρ1, hπ1]⟩
  have horth : ∀ z ∈ Γ, ⟪WithLp.toLp 2 (a₀, -T y₀), z⟫_ℂ = 0 := by
    intro z hz
    have := hle (ℂ ∙ (WithLp.toLp 2 (a₀, -T y₀) : WithLp 2 (H × V)))ᗮ
      (Submodule.isClosed_orthogonal _) (by
        rintro z ⟨g, hg, y, hy, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        simp [WithLp.prod_inner_apply, hco y hy g hg]) hz
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 this
  have hinl : ∀ g, ∀ x, inlL H V (ρ g x) = sumL (ρ g) (π g) (inlL H V x) := by
    intro g x
    simp [inlL_apply, sumL_apply]
  refine ⟨(WithLp.sndL 2 ℂ H V).comp (Γ.starProjection.comp (inlL H V)), ?_, ?_⟩
  · intro hB
    have hB' : ∀ x, (Γ.starProjection (inlL H V x)).ofLp.2 = 0 := fun x =>
      congrArg (fun f : H →L[ℂ] V => f x) hB
    rcases hirr (Γ.comap (inlL H V).toLinearMap) (hΓc.preimage (inlL H V).continuous)
      (fun g hg v hv => by
        have : inlL H V (ρ g v) ∈ Γ := by rw [hinl]; exact hinvt g hg _ hv
        exact this) with hL | hL
    · have hP : Γ.starProjection (inlL H V y₀) = 0 := by
        have e : Γ.starProjection (inlL H V y₀)
            = inlL H V (Γ.starProjection (inlL H V y₀)).ofLp.1 := by
          rw [inlL_apply (Γ.starProjection (inlL H V y₀)).ofLp.1, ← hB' y₀]
        have hm : (Γ.starProjection (inlL H V y₀)).ofLp.1 ∈ Γ.comap (inlL H V).toLinearMap := by
          have := Γ.starProjection_apply_mem (inlL H V y₀)
          rw [e] at this
          exact this
        rw [hL, Submodule.mem_bot] at hm
        rw [e, hm, map_zero]
      have ho := Submodule.sub_starProjection_mem_orthogonal (K := Γ) (inlL H V y₀)
      rw [hP, sub_zero] at ho
      have h0 := (Submodule.mem_orthogonal _ _).1 ho _ hy₀Γ
      have h0' : ⟪y₀, y₀⟫_ℂ = 0 := by
        simpa only [inlL_apply, WithLp.prod_inner_apply, inner_zero_right, add_zero] using h0
      exact hT (by rw [inner_self_eq_zero.1 h0', map_zero])
    · have hm : a₀ ∈ Γ.comap (inlL H V).toLinearMap := by rw [hL]; trivial
      have h0 := horth _ hm
      have h0' : ⟪a₀, a₀⟫_ℂ = 0 := by
        have e : (inlL H V).toLinearMap a₀ = WithLp.toLp 2 (a₀, 0) := rfl
        simpa only [e, WithLp.prod_inner_apply, inner_zero_right, add_zero] using h0
      have h2 := hco y₀ hy₀ 1 h1
      rw [inner_self_eq_zero.1 h0', inner_zero_left, hπ1] at h2
      exact hT (inner_self_eq_zero.1 h2.symm)
  · intro g hg x
    show (Γ.starProjection (inlL H V (ρ g x))).ofLp.2 = π g (Γ.starProjection (inlL H V x)).ofLp.2
    rw [hinl, hcomm g hg, sumL_apply]
end GlobalTheory.GraphIntertwiner
