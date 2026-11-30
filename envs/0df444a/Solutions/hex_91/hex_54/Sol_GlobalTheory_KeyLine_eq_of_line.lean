-- Prove2me | solution 1 for GlobalTheory.KeyLine.eq_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:46:15.597043+00:00
-- url     : https://prove2.me/submissions/dcd96ae4-5143-4408-ac46-6c8398c4f12a

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_81.hex_bb.Thm_GlobalTheory_KeyLine_exists_common_field
import Theorems.hex_df.hex_c0.Thm_GlobalTheory_KeyLine_mem_range_of_forall_eq
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_KeyLine_exists_field_extend
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_KeyLine_exists_localRing
import Theorems.hex_d8.hex_c4.Thm_GlobalTheory_KeyLine_exists_eq_C
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_84.hex_9a.Thm_GlobalTheory_KaFiniteUnit_exists_common_field
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial TensorProduct
open GlobalTheory GlobalTheory.KeyLine
namespace GlobalTheory.KeyLine
theorem _root_.solution {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (V : ∀ (R : Type) [CommRing R], (K[X] →+* R) → Rˣ → Prop)
    (hmap : ∀ (R R' : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']
      (ψ : K[X] →+* R) (g : R →+* R') (κ : Rˣ), V R ψ κ → V R' (g.comp ψ) (Units.map g.toMonoidHom κ))
    (huniq : ∀ (L : Type) [Field L] (ψ : K[X] →+* L) (κ κ' : Lˣ), V L ψ κ → V L ψ κ' → κ = κ')
    (hlift : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ψ : K[X] →+* O) (r : O →+* K) (κ : Kˣ),
      RingHom.ker r = IsLocalRing.maximalIdeal O → V K (r.comp ψ) κ →
      ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (j : O →+* O') (r' : O' →+* K)
        (u : O'ˣ), Function.Injective j ∧ r'.comp j = r ∧ V O' (j.comp ψ) u)
    (hunit : ∀ (a : K) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ψ : K[X] →+* O) (r : O →+* K)
      (L : Type) [Field L] (g : O →+* L) (κ : Lˣ) (u : O) (e : ℤ), r.comp ψ = evalRingHom a →
      RingHom.ker r = IsLocalRing.maximalIdeal O → Function.Injective g → V L (g.comp ψ) κ → (κ : L) ^ e = g u →
      e ≠ 0 → IsUnit u)
    {a₀ a₁ : K} {κ₀ κ₁ : Kˣ} (h₀ : V K (evalRingHom a₀) κ₀) (h₁ : V K (evalRingHom a₁) κ₁) : κ₀ = κ₁ := by
  let χ : K[X] →+* RatFunc K := algebraMap _ _
  have hχ : Function.Injective χ := IsFractionRing.injective _ _
  haveI : CharZero (RatFunc K) := (RingHom.charZero_iff (χ.comp C).injective).1 inferInstance

  have gen : ∀ (a : K) (κ : Kˣ), V K (evalRingHom a) κ → ∃ (E : Type) (_ : Field E) (i : RatFunc K →+* E) (μ : Eˣ),
      V E (i.comp χ) μ ∧ ∀ k : K, (μ : E) = i (χ (C k)) → (κ : K) = k := by
    intro a κ hκ
    obtain ⟨O, _, _, _, ψ, r, g, hr, hk, hg, hi⟩ := exists_localRing K a
    obtain ⟨O', _, _, _, j, r', u, hj, hr', hu⟩ := hlift O ψ r κ hk (hr ▸ hκ)
    have hψ : Function.Injective ψ := Function.Injective.of_comp (f := g) (by
      rw [← RingHom.coe_comp, hg]; exact hχ)
    obtain ⟨E, _, ι, i, hι, hi'⟩ := exists_field_extend (j.comp ψ) (hj.comp hψ)
    refine ⟨E, inferInstance, i, Units.map ι.toMonoidHom u, ?_, fun k hk => ?_⟩
    · rw [show i.comp χ = _ from hi']
      exact hmap _ _ _ ι u hu
    · have e : (u : O') = j (ψ (C k)) := hι ((show ι u = i (χ (C k)) from hk).trans (RingHom.congr_fun hi' (C k)))
      have h' := hmap _ _ _ r' u hu
      rw [← RingHom.comp_assoc, hr', hr] at h'
      rw [huniq K _ _ _ hκ h']
      change r' u = k
      rw [e]
      exact (RingHom.congr_fun hr' _).trans ((RingHom.congr_fun hr _).trans eval_C)
  obtain ⟨E₀, _, i₀, μ₀, v₀, e₀⟩ := gen a₀ κ₀ h₀
  obtain ⟨E₁, _, i₁, μ₁, v₁, e₁⟩ := gen a₁ κ₁ h₁
  obtain ⟨c, hc⟩ := mem_range_of_forall_eq i₀ μ₀ fun L _ g₁ g₂ hg => by
    have b₁ := hmap _ _ _ g₁ μ₀ v₀
    have b₂ := hmap _ _ _ g₂ μ₀ v₀
    rw [← RingHom.comp_assoc] at b₁ b₂
    rw [hg] at b₁
    exact congrArg Units.val (huniq L _ _ _ b₁ b₂)
  obtain ⟨k, rfl⟩ := exists_eq_C c (fun h => μ₀.ne_zero (by rw [← hc, h, map_zero]))
    fun a O _ _ _ ψ r g hr hk hg hi u e he hu => hunit a O ψ r E₀ (i₀.comp g) μ₀ u e hr hk (i₀.injective.comp hi)
      (by rw [RingHom.comp_assoc, hg]; exact v₀) (by rw [← hc, ← map_zpow₀, hu]; rfl) he
  obtain ⟨L, _, j₀, j₁, hj⟩ := exists_common_field i₀ i₁
  have b₀ := hmap _ _ _ j₀ μ₀ v₀
  have b₁ := hmap _ _ _ j₁ μ₁ v₁
  rw [← RingHom.comp_assoc] at b₀ b₁
  rw [hj] at b₀
  have e : j₀ μ₀ = j₁ μ₁ := congrArg Units.val (huniq L _ _ _ b₀ b₁)
  refine Units.ext ((e₀ k hc.symm).trans (e₁ k (j₁.injective ?_)).symm)
  rw [← e, ← hc]
  exact RingHom.congr_fun hj _
end GlobalTheory.KeyLine
