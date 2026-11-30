-- Prove2me | solution 1 for GlobalTheory.HermGlobal.exists_represent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:25:24.516853+00:00
-- url     : https://prove2.me/submissions/68c6264c-0fec-41cf-8778-266dd94b8397

import Mathlib
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Theorems.hex_d3.hex_b1.Thm_GlobalTheory_HermGlobal_exists_embedding_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_19.hex_49.Thm_GlobalTheory_LocalQuad_HermClass_exists_zero_coord_ne_zero
import Theorems.hex_85.hex_c9.Thm_GlobalTheory_LocalQuad_isotropic_of_indefinite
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
namespace GlobalTheory.HermGlobal
theorem _root_.solution (hc : ∀ t, σ (σ t) = t)
    (hF : ∀ t : E, σ t = t ↔ ∃ s : F, algebraMap F E s = t) {θ : E} (h0 : θ ≠ 0) (hθ : σ θ = -θ)
    {r : ℕ} (hr : 2 ≤ r) {g : Fin r → E}
    (hg : ∀ i, σ (g i) = g i) (hg0 : ∀ i, g i ≠ 0) {b : E} (hb : σ b = b) (hb0 : b ≠ 0)
    (hs : ∀ τ : E →+* ℂ, (∀ x, τ (σ x) = conj (τ x)) → ∃ i, (0 < (τ (g i)).re ↔ 0 < (τ b).re)) :
    ∃ z : Fin r → E, z ⬝ᵥ Matrix.diagonal g *ᵥ ((σ : E →+* E) ∘ z) = b := by
  obtain ⟨d, hd⟩ := (hF (θ * θ)).1 (by rw [map_mul, hθ]; ring)
  choose γ hγ' using fun i => (hF (g i)).1 (hg i)
  obtain ⟨κ, hκ'⟩ := (hF b).1 hb
  have hγ : ∀ i, γ i ≠ 0 := fun i h => hg0 i (by rw [← hγ', h, map_zero])
  have hκ : κ ≠ 0 := fun h => hb0 (by rw [← hκ', h, map_zero])
  have hd0 : d ≠ 0 := fun h => mul_ne_zero h0 h0 (by rw [← hd, h, map_zero])
  let a : Option (Fin r ⊕ Fin r) → F := fun o => o.elim (-κ) (Sum.elim γ fun i => -d * γ i)
  have ha : ∀ o, a o ≠ 0 := by
    rintro (_ | i | i)
    · exact neg_ne_zero.mpr hκ
    · exact hγ i
    · exact mul_ne_zero (neg_ne_zero.mpr hd0) (hγ i)
  obtain ⟨x, hx, hx0⟩ := isotropic_of_indefinite GlobalTheory.QNorm.hasseNormSt F a (by simp; omega) ha (by
    intro ρ
    rcases lt_or_gt_of_ne ((map_ne_zero ρ).2 hd0) with hρ | hρ
    · obtain ⟨τ, hτ, hτρ⟩ := exists_embedding_conj hc hF h0 hθ hd ρ hρ
      obtain ⟨i, hi⟩ := hs τ hτ
      rw [← hγ', ← hκ', hτρ, hτρ, Complex.ofReal_re, Complex.ofReal_re] at hi
      have n1 : ρ (γ i) ≠ 0 := (map_ne_zero ρ).mpr (hγ i)
      rcases lt_or_gt_of_ne ((map_ne_zero ρ).mpr hκ) with h | h
      · refine ⟨some (Sum.inl i), none, ?_, ?_⟩
        · exact lt_of_le_of_ne (not_lt.mp fun h' => absurd (hi.mp h') h.not_gt) n1
        · simpa [a] using h
      · refine ⟨none, some (Sum.inl i), ?_, hi.mpr h⟩
        simpa [a] using h
    · let i : Fin r := ⟨0, by omega⟩
      have e : ρ (a (some (Sum.inr i))) = -(ρ d * ρ (γ i)) := by simp [a]
      rcases lt_or_gt_of_ne ((map_ne_zero ρ).mpr (hγ i)) with h | h
      · exact ⟨some (Sum.inl i), some (Sum.inr i), h, by rw [e]; nlinarith⟩
      · exact ⟨some (Sum.inr i), some (Sum.inl i), by rw [e]; nlinarith, h⟩)
  obtain ⟨w, hw, hw0⟩ := exists_zero_coord_ne_zero ha hx hx0 none
  rw [Fintype.sum_option, Fintype.sum_sum_type] at hw0
  have hw1 := congrArg (algebraMap F E) hw0
  have hw2 : algebraMap F E (w none) ≠ 0 := (map_ne_zero _).2 hw
  simp only [a, Option.elim, Sum.elim_inl, Sum.elim_inr, map_add, map_mul, map_neg, map_pow, map_sum,
    hγ', hκ', hd, map_zero] at hw1
  refine ⟨fun i => (algebraMap F E (w (some (Sum.inl i))) +
    algebraMap F E (w (some (Sum.inr i))) * θ) / algebraMap F E (w none), ?_⟩
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, map_div₀, map_add, map_mul,
    RingHom.coe_coe, AlgEquiv.commutes, hθ]
  have : ∀ i, (algebraMap F E (w (some (Sum.inl i))) + algebraMap F E (w (some (Sum.inr i))) * θ) /
      algebraMap F E (w none) * (g i * ((algebraMap F E (w (some (Sum.inl i))) +
        algebraMap F E (w (some (Sum.inr i))) * -θ) / algebraMap F E (w none))) =
      (g i * algebraMap F E (w (some (Sum.inl i))) ^ 2 +
        -(θ * θ) * g i * algebraMap F E (w (some (Sum.inr i))) ^ 2) /
          algebraMap F E (w none) ^ 2 := by
    intro i
    field_simp
    ring
  simp only [this, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [div_eq_iff (pow_ne_zero 2 hw2)]
  linear_combination hw1
end GlobalTheory.HermGlobal
