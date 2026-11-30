-- Prove2me | solution 1 for GlobalTheory.SquareIso.char_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:45.342066+00:00
-- url     : https://prove2.me/submissions/62aacc95-e03c-4128-8a23-02201f5b4b54

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SquareIso
theorem _root_.solution {U : Set E} {χ : Fl g → E → ℂ}
    (hχ0 : ∀ l ∈ stdLat g, ∀ b ∈ U, χ l b ≠ 0)
    (hχ : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b ∈ U, χ (l + l') b = χ l b * χ l' b)
    {l : Fl g} (hl : l ∈ stdLat g) {b : E} (hb : b ∈ U) (n : ℤ) :
    χ (n • l) b = χ l b ^ n := by
  have h0 : χ 0 b = 1 := by
    have e := hχ 0 (zero_mem _) 0 (zero_mem _) b hb
    rw [add_zero] at e
    have hz := hχ0 0 (zero_mem _) b hb
    field_simp at e
    exact e.symm
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ k ih =>
    rw [add_smul, one_smul, hχ _ (Submodule.smul_mem _ _ hl) _ hl _ hb, ih,
      zpow_add_one₀ (hχ0 l hl b hb)]
  | pred k ih =>
    have e := hχ _ (Submodule.smul_mem _ (-(k : ℤ) - 1) hl) _ hl _ hb
    have hk : (-(k : ℤ) - 1) • l + l = (-(k : ℤ)) • l := by rw [sub_smul, one_smul]; abel
    rw [hk, ih] at e
    rw [zpow_sub_one₀ (hχ0 l hl b hb), e]
    field_simp [hχ0 l hl b hb]
end GlobalTheory.SquareIso
