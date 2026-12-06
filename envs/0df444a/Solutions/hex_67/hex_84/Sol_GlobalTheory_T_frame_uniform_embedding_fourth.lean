-- Prove2me | solution 1 for GlobalTheory.T.frame_uniform_embedding_fourth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:19:02.350721+00:00
-- url     : https://prove2.me/submissions/a9741a8b-2628-4a81-8afa-c8eba9bb7d5d

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingFourth
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingFourthStatement
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_MarkDict_markSpec_mul_inf
import Theorems.hex_b4.hex_9a.Thm_GlobalTheory_MarkDict_orth_mem_dom
import Theorems.hex_02.hex_65.Thm_GlobalTheory_MarkDict_unitary_of_reindex
import Theorems.hex_7a.hex_29.Thm_GlobalTheory_MarkUnit_mark_frame_unit
import Theorems.hex_e9.hex_25.Thm_GlobalTheory_RecDict_component_attained_at_base_frame
import Theorems.hex_dc.hex_39.Thm_GlobalTheory_T_frame_uniform_embedding_second
import Theorems.hex_fe.hex_81.Thm_GlobalTheory_T_frame_uniform_embedding_third
import Theorems.hex_59.hex_12.Thm_GlobalTheory_UnitFrames_frame_mul_triangular_orthonormal
import Theorems.hex_93.hex_94.Thm_GlobalTheory_UnitaryGlue_adelic_glue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
namespace GlobalTheory.MarkDict
set_option maxHeartbeats 1000000
theorem dictIsUnif_of_markSpec : ThetaUnifAV → Out.Laws → ∀ (D : D7) (Q : Par D), Q.Pins → ∀ (j : ℕ) (hj : InR D j) (σ' : KA Q.l →+* ℂ) (g : ℕ) (ty : Fin g → (D.host.E →+* ℂ)) (F : FamilyUnif (Q.Xo j) σ' ty), σ' (baseKA Q.l).ρ = Q.H.rt0 → IsTypeFn Q.H (Q.Dw j).p (Q.Dw j).q ty → ∀ (M : GlobalTheory.FrameUnif.ModelsOf F D.R.r) (io : (Q.Dw j).La →ₗ[𝓞 D.host.E] (Fin (D.sp.W j).rank → D.host.E)) (th : ∀ k, (M.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ), RecOK M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ → ∀ Kf : Subgroup (GA D (D.sp.W j)), IsLevelK (D.sp.W j) (D.host.g 0 * D.host.g 1) Kf → ∀ dict : GA D (D.sp.W j) → Σ k, Frame (M.X k).Ψ D.R.r, (∀ h, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h (dict h)) → (∀ h, (∃ p, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h p ∧ ∀ τ : (M.X p.1).Ψ, mat p.2 τ = x₀ τ.1) → ∀ τ : (M.X (dict h).1).Ψ, mat (dict h).2 τ = x₀ τ.1) → DictIsUnif (D.sp.W j) dict Kf th (D.sp.W_rank j hj.1 hj.2) := by
  intro hT hL D Q hQ j hj σ' g ty F h1 h2 M io th x₀ hrec Kf hK dict hd hpref
  have s1 := GlobalTheory.T.frame_uniform_embedding_second hT hL D Q hQ j hj σ' g ty F h1 h2 M io th x₀ hrec Kf hK
  have s2 := GlobalTheory.T.frame_uniform_embedding_third D Q hQ j hj σ' g ty F h1 h2 M io th x₀ hrec Kf hK
  have sc := GlobalTheory.RecDict.component_attained_at_base_frame D Q hQ j hj σ' g ty F h1 h2 M io th x₀ hrec
  have su := GlobalTheory.MarkUnit.mark_frame_unit D Q hQ j hj σ' g ty F h1 h2 M io th x₀ hrec
  obtain ⟨-, hW, -, -, hth, hx⟩ := hrec
  have s0 : ∀ h p, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h p →
      ∃ γ' ∈ (M.X p.1).Γ, dict h = ⟨p.1, lact γ' p.2⟩ := fun h p hp =>
    s1 h 1 1 p (dict h) (one_mem _) (one_mem _) hp (by rw [one_mul, mul_one]; exact hd h)
  refine ⟨fun γ hγ h => ?_, fun k hk h => ?_,
    ⟨fun c (τ : (M.X c).Ψ) => (x₀ τ.1 : Fin D.R.r → Fin D.R.r → ℂ), fun c => ⟨?_, ?_⟩, fun h h' hh' => ?_⟩,
    fun h => (su h _ (hd h)).1, fun c x hxd => ?_, ?_⟩
  · exact s1 h γ 1 _ _ hγ (one_mem _) (hd h) (by rw [mul_one]; exact hd _)
  · exact s1 h 1 k _ _ (one_mem _) hk (hd h) (by rw [one_mul]; exact hd _)
  · exact orth_mem_dom _ x₀ (hx c)
  · obtain ⟨h, -, p, rfl, hp0, hp⟩ := sc c
    have e := hpref h ⟨p, hp, hp0⟩
    obtain ⟨γ', -, e'⟩ := s0 h p hp
    refine ⟨h, ?_⟩
    rw [e'] at e ⊢
    exact congrArg (Sigma.mk p.1) (funext fun τ => e τ)
  · exact s0 _ _ (markSpec_mul_inf M _ _ io th x₀ hx h h' hh' _ (hd h))
  · obtain ⟨h, -, p, rfl, hp0, hp⟩ := sc c
    obtain ⟨a1, a2⟩ := GlobalTheory.UnitFrames.frame_mul_triangular_orthonormal D.host.E D.R.r (M.X p.1).p0
      (M.X p.1).Ψ (M.X p.1).Gm (M.X p.1).Gm_herm
    obtain ⟨x₁, b, hb, hx₁, rfl⟩ := a1 x hxd
    choose u hu hux using fun τ : (M.X p.1).Ψ => a2 τ.1 (x₀ τ.1) (mat (rmul x b) τ) (hx p.1 τ.1 τ.2)
      ((hx₁ τ).trans (hx p.1 τ.1 τ.2).symm)
    have hG : ∀ τ : D.host.E →+* ℂ, (M.X p.1).Gm.map τ = -(Matrix.reindex (finCongr (D.sp.W_rank j hj.1 hj.2))
        (finCongr (D.sp.W_rank j hj.1 hj.2)) ((D.sp.W j).gram.map τ)).transpose := by
      intro τ
      rw [(hW p.1).1]
      ext a b
      simp
    obtain ⟨h', hh', hu'⟩ := ((GlobalTheory.UnitaryGlue.adelic_glue D (D.sp.W j)).2 (M.X p.1).Ψ (th p.1) (M.X p.1).cmType
      (hth p.1)).2.2.2 (fun τ => Matrix.reindex (finCongr (D.sp.W_rank j hj.1 hj.2)).symm
        (finCongr (D.sp.W_rank j hj.1 hj.2)).symm (u τ))
      (fun τ => unitary_of_reindex _ _ _ (by rw [← hG]; exact hu τ))
    obtain ⟨γ', hγ', e'⟩ := s0 _ _ (markSpec_mul_inf M _ _ io th x₀ hx h h' hh' _ hp)
    refine ⟨h * h', γ', hγ', b, hb, e'.trans (congrArg (Sigma.mk p.1) (funext fun τ => ?_))⟩
    have hdet : IsUnit (x₀ τ.1).det := isUnit_iff_ne_zero.2 (orth_mem_dom (M.X p.1) x₀ (hx p.1) τ).1
    show (γ' : Matrix _ _ D.host.E).map τ.1 * (mat p.2 τ * ((x₀ τ.1)⁻¹ *
      Matrix.reindex (finCongr (D.sp.W_rank j hj.1 hj.2)) (finCongr (D.sp.W_rank j hj.1 hj.2))
        (archM (D.sp.W j) (th p.1 τ) h') * x₀ τ.1)) = ((γ' : Matrix _ _ D.host.E).map τ.1 * mat x τ) * mat b τ
    have hxb : mat x τ * mat b τ = u τ * x₀ τ.1 := hux τ
    rw [hp0 τ, hu' τ, ← Matrix.reindex_symm, Equiv.apply_symm_apply, Matrix.mul_assoc _ (mat x τ), hxb,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  · rintro h h' ⟨γ', hγ', e⟩
    exact s2 h h' (dict h) γ' hγ' (hd h) (by rw [← e]; exact hd h')
end GlobalTheory.MarkDict
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
set_option maxHeartbeats 1000000
theorem solution : ThetaUnifAV → Out.Laws → ∀ (D : D7) (Q : Par D), Q.Pins → ∀ (j : ℕ) (hj : InR D j) (σ' : KA Q.l →+* ℂ) (g : ℕ) (ty : Fin g → (D.host.E →+* ℂ)) (F : FamilyUnif (Q.Xo j) σ' ty), σ' (baseKA Q.l).ρ = Q.H.rt0 → IsTypeFn Q.H (Q.Dw j).p (Q.Dw j).q ty → ∀ (M : GlobalTheory.FrameUnif.ModelsOf F D.R.r) (io : (Q.Dw j).La →ₗ[𝓞 D.host.E] (Fin (D.sp.W j).rank → D.host.E)) (th : ∀ k, (M.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ), RecOK M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ → ∀ Kf : Subgroup (GA D (D.sp.W j)), IsLevelK (D.sp.W j) (D.host.g 0 * D.host.g 1) Kf → ∀ dict : GA D (D.sp.W j) → Σ k, Frame (M.X k).Ψ D.R.r, (∀ h, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h (dict h)) → (∀ h, (∃ p, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h p ∧ ∀ τ : (M.X p.1).Ψ, mat p.2 τ = x₀ τ.1) → ∀ τ : (M.X (dict h).1).Ψ, mat (dict h).2 τ = x₀ τ.1) → DictIsUnif (D.sp.W j) dict Kf th (D.sp.W_rank j hj.1 hj.2) := by
  first | exact @GlobalTheory.MarkDict.dictIsUnif_of_markSpec | exact GlobalTheory.MarkDict.dictIsUnif_of_markSpec | (intros; apply GlobalTheory.MarkDict.dictIsUnif_of_markSpec <;> assumption)
