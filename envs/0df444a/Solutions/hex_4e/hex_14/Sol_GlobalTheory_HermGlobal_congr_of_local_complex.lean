-- Prove2me | solution 1 for GlobalTheory.HermGlobal.congr_of_local_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:36.982142+00:00
-- url     : https://prove2.me/submissions/7a7f739f-fdb1-4180-be24-a7f04b32a400

import Mathlib
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Theorems.hex_4a.hex_4a.Thm_GlobalTheory_HermGlobal_involutive_and_fixed
import Theorems.hex_83.hex_25.Thm_GlobalTheory_HermGlobal_CongrOver_exists_sq_sub
import Theorems.hex_d3.hex_b1.Thm_GlobalTheory_HermGlobal_exists_embedding_conj
import Theorems.hex_1a.hex_f3.Thm_GlobalTheory_HermGlobal_congr_of_invariants
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_cd.hex_5b.Thm_GlobalTheory_Inertia_posIndex_congr
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_Published_HasseNormSt_of_isSquare
import Theorems.hex_56.hex_02.Thm_GlobalTheory_Published_Landherr_re_det_div_pos
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open GlobalTheory.LocalQuad GlobalTheory.LocalQuad.HermClass
open GlobalTheory GlobalTheory.HermGlobal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E}
variable [Algebra.IsQuadraticExtension F E] {r : ℕ} {G G' : Matrix (Fin r) (Fin r) E}
namespace GlobalTheory.HermGlobal
theorem _root_.solution (hσ : σ ≠ 1) (hG : ∀ a b, σ (G a b) = G b a)
    (hG' : ∀ a b, σ (G' a b) = G' b a) (hd : G.det ≠ 0) (hd' : G'.det ≠ 0)
    (hf : ∀ v : HeightOneSpectrum (𝓞 F), CongrOver σ (v.adicCompletion F) G G')
    (hi : ∀ τ : E →+* ℂ, (∀ x, τ (σ x) = conj (τ x)) → ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
      G'.map τ = Qᵀ * G.map τ * Q.map conj) :
    ∃ P : Matrix (Fin r) (Fin r) E, P.det ≠ 0 ∧ G' = Pᵀ * G * P.map σ := by
  obtain ⟨hc, hF, θ, h0, hθ⟩ := involutive_and_fixed hσ
  refine congr_of_invariants hσ hG hG' hd hd' (fun τ hτ => ?_) ?_
  · obtain ⟨Q, hQ, h⟩ := hi τ hτ
    rw [h, GlobalTheory.Inertia.posIndex_congr _ hQ]
  · have hdet : ∀ M : Matrix (Fin r) (Fin r) E, (∀ a b, σ (M a b) = M b a) → σ M.det = M.det := by
      intro M hM
      rw [← Matrix.det_transpose M]
      refine (RingHom.map_det (σ : E →+* E) Mᵀ).trans ?_
      rw [Matrix.det_transpose M]
      congr 1
      ext a b
      exact hM b a
    obtain ⟨a, ha⟩ := (hF (G.det / G'.det)).1 (by rw [map_div₀, hdet G hG, hdet G' hG'])
    obtain ⟨d, hdθ⟩ := (hF (θ * θ)).1 (by rw [map_mul, hθ]; ring)
    have hd0 : d ≠ 0 := fun h => mul_ne_zero h0 h0 (by rw [← hdθ, h, map_zero])
    have ha0 : a ≠ 0 := fun h => div_ne_zero hd hd' (by rw [← ha, h, map_zero])
    obtain ⟨x, y, hxy⟩ := GlobalTheory.QNorm.hasseNormSt F d a hd0 ha0
      (fun ρ => by
        rcases lt_or_gt_of_ne ((map_ne_zero ρ).2 hd0) with hρ | hρ
        · obtain ⟨τ, hτ, hτρ⟩ := exists_embedding_conj hc hF h0 hθ hdθ ρ hρ
          have h2 := GlobalTheory.Published.Landherr.re_det_div_pos hd τ (hi τ hτ)
          rw [← ha, hτρ, Complex.ofReal_re] at h2
          exact ⟨√(ρ a), 0, by rw [Real.sq_sqrt h2.le]; ring⟩
        · exact GlobalTheory.Published.HasseNormSt.of_isSquare hρ.ne' (Real.isSquare_iff.2 hρ.le) _)
      (fun v => (hf v).exists_sq_sub hc hF h0 hθ hdθ hd' ha)
    refine ⟨algebraMap F E x + algebraMap F E y * θ, ?_⟩
    rw [← ha, hxy]
    simp only [map_add, map_sub, map_mul, map_pow, AlgEquiv.commutes, hθ, hdθ]
    ring
end GlobalTheory.HermGlobal
