-- Prove2me | solution 1 for GlobalTheory.TameQuot.tame_symbol_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:57:20.726976+00:00
-- url     : https://prove2.me/submissions/5cad4159-8e4b-4587-9326-cadc768643aa

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_TameQuot_cycMod_eq_one
import Theorems.hex_5d.hex_8f.Thm_GlobalTheory_TameQuot_dvd_of_isProGen
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_TameQuot_exponent_unique
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_TameQuot_exists_kummer
import Theorems.hex_17.hex_5f.Thm_GlobalTheory_TameQuot_exists_isUnit_kummer
import Theorems.hex_35.hex_30.Thm_GlobalTheory_TameQuot_cupT_apply
import Theorems.hex_ab.hex_48.Thm_GlobalTheory_TameQuot_cupT_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.TameQuot
theorem _root_.solution (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal)
    (hq : normV v ≡ 1 [MOD l ^ n]) {ζ x : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n))
    (hx : IsUnifRoot v (l ^ n) x) {γ : Dec (F := F) A} {c : ZMod (l ^ n)}
    (hγ : (γ : G F Ω) ∈ Ine (F := F) A) (hc : (γ : G F Ω) x = ζ ^ c.val * x) :
    (IsProGen F A l (γ : G F Ω) → IsUnit c) ∧
      ∀ inv : H2 (muDec F A l n) →ₗ[ZMod (l ^ n)] ZMod (l ^ n), IsInvariantMap A v ζ inv →
      ∀ φ : Dec (F := F) A, IsFrob A (normV v) (φ : G F Ω) →
      ∀ (z : Z1 (trivDec F A l n)) (y : Z1 (muDec F A l n)),
        (Submodule.Quotient.mk y : H1 (muDec F A l n)) ∈
          H1ur (muDec F A l n) ((Ine (F := F) A).subgroupOf (Dec (F := F) A)) →
        c * inv (cupMu F A l n (Submodule.Quotient.mk z) (Submodule.Quotient.mk y)) =
          -(z.1 γ * y.1 φ) := by
  have hμ := cycMod_eq_one hA hl hq
  obtain ⟨κ, hκ⟩ := exists_kummer (A := A) hζ hx
  obtain ⟨κ, rfl⟩ := (toMu hμ).surjective κ
  have hu := exists_isUnit_kummer hA hζ hx hκ
  obtain rfl : c = κ.1 γ := exponent_unique hζ hx.ne_zero hc (hκ γ)
  refine ⟨fun h => ?_, fun inv hinv φ hφ z y hy => ?_⟩
  · obtain ⟨σ, hσ, hu⟩ := hu
    exact isUnit_of_dvd_unit (dvd_of_isProGen κ h hσ) hu
  obtain ⟨y, rfl⟩ := (toMu hμ).surjective y
  have hy' : ∀ g : Dec (F := F) A, g.1 ∈ Ine (F := F) A → y.1 g = 0 := fun g hg => by
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 hy)
    exact (hm ⟨g, hg⟩).trans (sub_eq_zero.2 (muDec_apply hμ g m))
  obtain ⟨b, h1, h2⟩ := cupT_eq hμ hA hl hu z
  rw [← cupT_apply, h2 y hy', map_neg, map_smul, cupT_apply, hinv x hx _ hκ y hy' φ hφ, h1 γ hγ]
  change _ = -(b * κ.1 γ * y.1 φ)
  rw [smul_eq_mul]
  ring
end GlobalTheory.TameQuot
