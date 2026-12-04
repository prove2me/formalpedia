-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.jet_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:37.79127+00:00
-- url     : https://prove2.me/submissions/202b2524-b089-4df7-b741-abe3187c042f

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_61.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetExtensionSquareZeroStatement
import Definitions.hex_5e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetMorphismExtendingTranslation
import Theorems.hex_42.hex_df.Thm_GlobalTheory_AnPer_Charts_tsze_expand_fst_snd
import Theorems.hex_a6.hex_c5.Thm_GlobalTheory_T_exists_jet_extension_square_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
namespace GlobalTheory.AnPer.Charts
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F) {l : Λ}
    {k k' : K.K} (e : K.le l k' k), ∃ χ : K.jet k ⟶ K.jet k', χ.deg = l ∧
      jet0 k ≫ χ = ptHom (K.triv k') e ≫ jet0 k' ∧ jet1 k ≫ χ = ptHom (K.triv k') e ≫ jet1 k' ∧
      ∀ x : TrivSqZeroExt (Hol (K.W k)) (Fin g → Hol (K.W k)),
        (TrivSqZeroExt.fst (R := Hol (K.W k')) (M := Fin g → Hol (K.W k')) (χ.φ x) = sh e x.fst) ∧
        ∀ a, TrivSqZeroExt.snd (R := Hol (K.W k')) (M := Fin g → Hol (K.W k')) (χ.φ x) a = sh e (x.snd a) := by
  intro I _ g Λ _ F K l k k' e
  have hf1 : ∀ y : Hol (K.W k), (ptHom (K.triv k') e ≫ jet0 k').φ y = TrivSqZeroExt.inl (sh e y) := fun y ↦ by
    change TrivSqZeroExt.inl (sh (K.le_refl k') (sh e y)) = _
    rw [sh_refl]
  have hf2 : ∀ y : Hol (K.W k), (ptHom (K.triv k') e ≫ jet1 k').φ y =
      TrivSqZeroExt.inl (sh e y) + TrivSqZeroExt.inr (fun a ↦ dw a (sh e y)) := fun y ↦ rfl
  obtain ⟨χ, hdeg, h0, h1, hφ⟩ := GlobalTheory.T.exists_jet_extension_square_zero K (T := K.jet k') (ptHom (K.triv k') e ≫ jet0 k')
    (ptHom (K.triv k') e ≫ jet1 k') (fun a ↦ TrivSqZeroExt.inr (Pi.single a 1)) rfl (fun _ ↦ rfl)
    (fun a b ↦ TrivSqZeroExt.inr_mul_inr _ _ _) (fun x ↦ by
      rw [hf2, hf1]
      simp only [hf1]
      rw [tsze_expand]
      simp only [dw_sh])
  refine ⟨χ, hdeg.trans (add_zero l), h0, h1, fun x ↦ ?_⟩
  have hx : χ.φ x = TrivSqZeroExt.inl (sh e x.fst) +
      ∑ a, TrivSqZeroExt.inl (sh e (x.snd a)) * TrivSqZeroExt.inr (Pi.single a 1) := by
    rw [hφ, hf1]
    simp only [hf1]
  rw [hx]
  exact tsze_expand_fst_snd (sh e x.fst) (fun a ↦ sh e (x.snd a))
end GlobalTheory.AnPer.Charts
