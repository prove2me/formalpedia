-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:55:21.785162+00:00
-- url     : https://prove2.me/submissions/4b895863-7fab-4b45-8af2-40db3c5700f8

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
namespace GlobalTheory.RigidGeneric
theorem _root_.solution {R K A A' V V' : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [CommRing A'] (κ : K →+* A) (κ' : K →+* A') (f : V → A) (f' : V' → A')
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (lin : ∀ a b c, ∃ d, f d = f a + κ c * f b) (lin' : ∀ a b c, ∃ d, f' d = f' a + κ' c * f' b)
    (T : V' → V → Prop)
    (hl : ∀ (c : R) a' a b' b, T a' a → T b' b → ∃ d' d, T d' d ∧ f' d' = f' a' + κ' (algebraMap R K c) * f' b' ∧
      f d = f a + κ (algebraMap R K c) * f b)
    (hz : ∀ a' a, T a' a → (f' a' = 0 ↔ f a = 0))
    (he : ∀ a, ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f b = κ (algebraMap R K c) * f a)
    (he' : ∀ a', ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f' b' = κ' (algebraMap R K c) * f' a') :
    ∃ θ : V' ≃ V, (∀ a' a, θ a' = a ↔ ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f' b' = κ' (algebraMap R K c) * f' a' ∧
        f b = κ (algebraMap R K c) * f a) ∧
      ∀ (c : K) a b d, f' d = f' a + κ' c * f' b → f (θ d) = f (θ a) + κ c * f (θ b) := by
  let Θ : V' → V → Prop := fun a' a => ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f' b' = κ' (algebraMap R K c) * f' a' ∧
    f b = κ (algebraMap R K c) * f a
  have ne : ∀ {c : R}, c ≠ 0 → algebraMap R K c ≠ 0 := fun h => (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 h
  have add : ∀ (x : K) a' a b' b d' d, Θ a' a → Θ b' b → f' d' = f' a' + κ' x * f' b' → f d = f a + κ x * f b →
      Θ d' d := by
    rintro x a' a b' b d' d ⟨c₁, h₁, p', p, hp, e₁', e₁⟩ ⟨c₂, h₂, q', q, hq, e₂', e₂⟩ e' e
    obtain ⟨n, m, hm, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hm₀ : m ≠ 0 := nonZeroDivisors.ne_zero hm
    obtain ⟨u', u, hu, eu', eu⟩ := hl (m * c₂ - 1) _ _ _ _ hp hp
    obtain ⟨v', v, hv, ev', ev⟩ := hl (n * c₁) _ _ _ _ hu hq
    have k : algebraMap R K m * (algebraMap R K n / algebraMap R K m) = algebraMap R K n :=
      mul_div_cancel₀ _ (ne hm₀)
    have k₁ := congrArg κ k
    have k₂ := congrArg κ' k
    refine ⟨m * c₁ * c₂, mul_ne_zero (mul_ne_zero hm₀ h₁) h₂, v', v, hv, ?_, ?_⟩
    · rw [ev', eu', e', e₁', e₂']
      simp only [map_mul, map_sub, map_one] at k₂ ⊢
      rw [← k₂]; ring
    · rw [ev, eu, e, e₁, e₂]
      simp only [map_mul, map_sub, map_one] at k₁ ⊢
      rw [← k₁]; ring
  have zero : ∀ a' a, Θ a' a → (f' a' = 0 ↔ f a = 0) := by
    rintro a' a ⟨c, h, p', p, hp, e', e⟩
    have := hz _ _ hp
    rwa [e', e, ((ne h).isUnit.map κ').mul_right_eq_zero, ((ne h).isUnit.map κ).mul_right_eq_zero] at this
  have uniq : ∀ a' a b' b, Θ a' a → Θ b' b → (a' = b' ↔ a = b) := fun a' a b' b ha hb => by
    obtain ⟨d', e'⟩ := lin' a' b' (-1)
    obtain ⟨d, e⟩ := lin a b (-1)
    have := zero _ _ (add _ _ _ _ _ _ _ ha hb e' e)
    rwa [e', e, map_neg, map_neg, map_one, map_one, neg_one_mul, neg_one_mul, add_neg_eq_zero, add_neg_eq_zero,
      hf.eq_iff, hf'.eq_iff] at this
  have ex' : ∀ a', ∃ a, Θ a' a := fun a' => by
    obtain ⟨c, h, p', p, hp, e⟩ := he' a'
    obtain ⟨a, ha⟩ := lin p p ((algebraMap R K c)⁻¹ - 1)
    refine ⟨a, c, h, p', p, hp, e, ?_⟩
    have k := congrArg κ (mul_inv_cancel₀ (ne h))
    rw [ha, map_sub, map_one]
    rw [map_mul, map_one] at k
    linear_combination (-f p) * k
  have ex : ∀ a, ∃ a', Θ a' a := fun a => by
    obtain ⟨c, h, p', p, hp, e⟩ := he a
    obtain ⟨a', ha⟩ := lin' p' p' ((algebraMap R K c)⁻¹ - 1)
    refine ⟨a', c, h, p', p, hp, ?_, e⟩
    have k := congrArg κ' (mul_inv_cancel₀ (ne h))
    rw [ha, map_sub, map_one]
    rw [map_mul, map_one] at k
    linear_combination (-f' p') * k
  choose t ht using ex'
  choose s hs using ex
  refine ⟨⟨t, s, fun a' => (uniq _ _ _ _ (hs _) (ht a')).2 rfl, fun a => (uniq _ _ _ _ (ht _) (hs a)).1 rfl⟩,
    fun a' a => ⟨fun h => h ▸ ht a', fun h => (uniq _ _ _ _ (ht a') h).1 rfl⟩, fun c a b d e => ?_⟩
  obtain ⟨d₁, e₁⟩ := lin (t a) (t b) c
  exact (congrArg f ((uniq _ _ _ _ (ht d) (add c _ _ _ _ _ _ (ht a) (ht b) e e₁)).1 rfl)).trans e₁
end GlobalTheory.RigidGeneric
