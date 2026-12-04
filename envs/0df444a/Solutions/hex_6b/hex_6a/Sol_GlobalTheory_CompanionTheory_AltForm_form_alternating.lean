-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.form_alternating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:47:54.695891+00:00
-- url     : https://prove2.me/submissions/f682b4e2-9d90-478a-93f3-183829298822

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_1e.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_rep_perm
import Theorems.hex_5f.hex_60.Thm_GlobalTheory_CompanionTheory_AltForm_rep_sq
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_CompanionTheory_AltForm_rep_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil)
    {d : ℕ} (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) (j q : ℕ) (r : ℤ) (hr : r = j + q)
    (I : Fin j → Fin d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D) (c : CH.H (gr Fil r) j),
    Rep (Fil r) (Fil (r + 1)) (E.form σ I x) c →
      (¬ Function.Injective I → c = 0) ∧
      (∀ π : Equiv.Perm (Fin j), Rep (Fil r) (Fil (r + 1)) (E.form σ (I ∘ π) x) ((Equiv.Perm.sign π : ℤ) • c)) ∧
      ∀ σ' : ∀ T : C, E.D ⟶ T, Rep (Fil r) (Fil (r + 1)) (E.form σ' I x) c := by
  intro R _ C _ Φ Fil hF d E σ hc j q r hr I x hx c h
  have hr' : r = ((j + q : ℕ) : ℤ) := by push_cast; exact hr
  subst hr'
  refine ⟨fun hI => ?_, fun π => rep_perm E hF σ hc hx π I c h, fun σ' => rep_change E hF σ σ' hc hx I h⟩
  have hex : ∃ a b, a < b ∧ I a = I b := by
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, I a = I b ∧ a ≠ b := by simpa [Function.Injective] using hI
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, b, hlt, hab⟩
    · exact ⟨b, a, hlt, hab.symm⟩
  obtain ⟨a, b, hlt, hab⟩ := hex
  cases j with
  | zero => exact a.elim0
  | succ j =>
    have ha : (a : ℕ) < j := by have := b.isLt; have : (a : ℕ) < b := hlt; omega
    let k : Fin j := ⟨a, ha⟩
    have hka : k.castSucc = a := Fin.ext rfl
    have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
    have hnb : k.castSucc ≠ b := by rw [hka]; exact hlt.ne
    have h1 := rep_perm E hF σ hc hx (Equiv.swap k.succ b) I c h
    have h2 : (I ∘ Equiv.swap k.succ b) k.castSucc = (I ∘ Equiv.swap k.succ b) k.succ := by
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne hnb, Equiv.swap_apply_left, hka, hab]
    have h3 := rep_sq E hF σ hc hx _ k h2 h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap k.succ b)) with e | e
    · rw [e] at h3; simpa using h3
    · rw [e] at h3; simpa using h3
end GlobalTheory.CompanionTheory.AltForm
