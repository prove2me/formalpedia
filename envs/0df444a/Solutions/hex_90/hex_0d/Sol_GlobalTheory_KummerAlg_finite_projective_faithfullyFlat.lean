-- Prove2me | solution 1 for GlobalTheory.KummerAlg.finite_projective_faithfullyFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:01.259028+00:00
-- url     : https://prove2.me/submissions/13bc70a4-c7ef-4db5-814b-b33e03b267a3

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat
import Theorems.hex_4f.hex_77.Thm_GlobalTheory_KummerAlg_smul_top_ne_top
import Theorems.hex_ed.hex_83.Thm_GlobalTheory_KummerAlg_away_finite_projective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerAlg
namespace GlobalTheory.KummerAlg
theorem _root_.solution : ∀ (B : Type) [CommRing B] (L : Type) [AddCommGroup L]
    [Module B L] [Module.Invertible B L] (q : ℕ) (φ : MultilinearMap B (fun _ : Fin q => L) B),
    0 < q → (∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) →
    Module.Finite B (GlobalTheory.KummerAlg.Alg φ) ∧ Module.Projective B (GlobalTheory.KummerAlg.Alg φ) ∧
      Module.FaithfullyFlat B (GlobalTheory.KummerAlg.Alg φ) := by
  intro B _ L _ _ _ q φ hq hφ
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  let s : Set B := Set.range (fun e : L => φ (fun _ => e))
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨e, he⟩ := hφ m hm.isPrime
    exact he (hsm (Ideal.subset_span ⟨e, rfl⟩))
  let F : s → Type := fun g => Localization.Away g.1 ⊗[B] Alg φ
  let ϕ : ∀ g : s, Alg φ →ₗ[B] F g := fun g => TensorProduct.mk B (Localization.Away g.1) (Alg φ) 1
  have hfp : ∀ g : s, Module.Finite (Localization.Away g.1) (F g) ∧
      Module.Projective (Localization.Away g.1) (F g) := by
    rintro ⟨_, e, rfl⟩
    exact away_finite_projective φ e
  haveI (g : s) : Module.Finite (Localization.Away g.1) (F g) := (hfp g).1
  haveI (g : s) : Module.Projective (Localization.Away g.1) (F g) := (hfp g).2
  haveI (g : s) : IsLocalizedModule (Submonoid.powers g.1) (ϕ g) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g.1) (Localization.Away g.1) (ϕ g)).2
      (TensorProduct.isBaseChange B (Alg φ) (Localization.Away g.1))
  haveI (g : s) : Module.Flat B (F g) := by
    haveI : Module.Flat B (Localization.Away g.1) := IsLocalization.flat _ (Submonoid.powers g.1)
    haveI : Module.Flat (Localization.Away g.1) (F g) := Module.Flat.of_projective
    exact Module.Flat.trans B (Localization.Away g.1) (F g)
  haveI : Module.FinitePresentation B (Alg φ) :=
    Module.FinitePresentation.of_localizationSpan' s hs (Mₚ := F)
      (Rₚ := fun g : s => Localization.Away g.1) ϕ
      fun _ => Module.finitePresentation_of_projective _ _
  haveI : Module.Flat B (Alg φ) :=
    Module.flat_of_isLocalized_span B (Alg φ) s hs F ϕ fun _ => inferInstance
  refine ⟨inferInstance, Module.Flat.projective_of_finitePresentation, ?_⟩
  constructor
  intro m hm
  obtain ⟨e, he⟩ := hφ m hm.isPrime
  exact smul_top_ne_top φ m e he
end GlobalTheory.KummerAlg
