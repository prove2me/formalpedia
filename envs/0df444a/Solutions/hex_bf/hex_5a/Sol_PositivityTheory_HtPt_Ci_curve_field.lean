-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.curve_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:56.506845+00:00
-- url     : https://prove2.me/submissions/5a8ad1a8-9efa-430d-8ed9-26f32e7823a2

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c1.hex_5a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiField
import Theorems.hex_47.hex_4c.Thm_PositivityTheory_HtPt_Ci_cone_homog
import Theorems.hex_81.hex_f0.Thm_PositivityTheory_HtPt_Ci_birational_of_frac
import Theorems.hex_31.hex_7c.Thm_PositivityTheory_HtPt_Ci_isFunctionField_of_dim
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal
import Theorems.hex_83.hex_cd.Thm_PositivityTheory_HtPt_Gf_natCast_mem_of_charOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
open MvPolynomial PositivityTheory.HtPt.Gf
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution : ∀ (B : Type) [Fintype B] (J : B → Type) [∀ k, Fintype (J k)] (W : Ideal (MRing J)) (p : ℕ) [Fact p.Prime], IsMultiProjPrime W → charOf W = p → ringKrullDim (MRing J ⧸ W) = ((1 + Fintype.card B : ℕ) : WithBot ℕ∞) → ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K) (_ : GroundTheory.FunctionField.IsFunctionField (ZMod p) K) (w : (Σ k, J k) → K), mCoordIdeal w = W ∧ Birational w ∧ ∀ k, ∃ c, w ⟨k, c⟩ ≠ 0 := by
  intro B _ J _ W p _ ⟨hprime, ⟨S, hS, hWS⟩, hrel⟩ hchar hdim
  choose c hc using hrel
  have hp := natCast_mem_of_charOf hchar
  let F := FractionRing (MRing J ⧸ W)
  let π : MRing J →+* F := (algebraMap (MRing J ⧸ W) F).comp (Ideal.Quotient.mk W)
  have hπ : ∀ f, π f = 0 ↔ f ∈ W := fun f => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (MRing J ⧸ W) F)
  have ht : ∀ k, π (X ⟨k, c k⟩) ≠ 0 := fun k h => hc k ((hπ _).1 h)
  let w' : (Σ k, J k) → F := fun q => π (X q) / π (X ⟨q.1, c q.1⟩)
  let K := Subfield.closure (Set.range w')
  let w : (Σ k, J k) → K := fun q => ⟨w' q, Subfield.subset_closure ⟨q, rfl⟩⟩
  have hw : ∀ k, w ⟨k, c k⟩ = 1 := fun k => Subtype.ext (div_self (ht k))
  have hK : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (K.subtype.injective (by
    rw [map_natCast, map_zero, ← map_natCast π, hπ]; exact hp))
  let ε : MvPolynomial B K →+* F := eval₂Hom K.subtype fun k => π (X ⟨k, c k⟩)
  have hε : ε.comp (mConeMap w).toRingHom = π := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun q => ?_
    · simp
    · change ε (mConeMap w (X q)) = _
      rw [mConeMap, aeval_X, map_mul, eval₂Hom_C, eval₂Hom_X']
      exact div_mul_cancel₀ _ (ht _)
  have hε' : ∀ f, ε (mConeMap w f) = π f := fun f => RingHom.congr_fun hε f
  have hW : mCoordIdeal w = W := by
    refine le_antisymm (fun f hf => (hπ f).1 ?_) (hWS.le.trans (Ideal.span_le.2 fun f hf => ?_))
    · rw [← hε', show mConeMap w f = 0 from hf, map_zero]
    · obtain ⟨a, ha⟩ := hS f hf
      refine mem_mCoordIdeal ha ?_
      have h1 := (hε' f).trans ((hπ f).2 (hWS.ge (Ideal.subset_span hf)))
      rw [cone_homog w ha, map_mul, eval₂Hom_C, map_prod, mul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact (map_eq_zero_iff _ K.subtype.injective).1 h1
      · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h1
        rw [map_pow, eval₂Hom_X'] at hk
        exact absurd hk (pow_ne_zero _ (ht k))
  have hb : Birational w := birational_of_frac hw fun s => by
    have hr : Subring.closure (Set.range w') ≤ (K.subtype.comp (aeval w : MRing J →ₐ[ℤ] K).toRingHom).range := by
      refine Subring.closure_le.2 ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨X q, congrArg K.subtype (aeval_X w q)⟩
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 s.2
    obtain ⟨f, rfl⟩ := hr hy
    obtain ⟨g, rfl⟩ := hr hz
    have e' : aeval w f / aeval w g = s := K.subtype.injective (by rw [map_div₀]; exact e)
    by_cases h0 : aeval w g = 0
    · exact ⟨0, 1, by simp, by simp [← e', h0]⟩
    · exact ⟨f, g, h0, (div_eq_iff h0).1 e'⟩
  let _ := ZMod.algebra K p
  exact ⟨K, inferInstance, inferInstance, isFunctionField_of_dim hw hb hW hp hdim, w, hW, hb,
    fun k => ⟨c k, hw k ▸ one_ne_zero⟩⟩
end PositivityTheory.HtPt.Ci
