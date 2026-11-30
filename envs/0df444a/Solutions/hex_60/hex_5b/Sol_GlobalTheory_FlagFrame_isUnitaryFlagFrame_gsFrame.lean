-- Prove2me | solution 1 for GlobalTheory.FlagFrame.isUnitaryFlagFrame_gsFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:02:29.943982+00:00
-- url     : https://prove2.me/submissions/ac961c61-7965-48fd-bd46-fc3eb6b1b4a1

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_0e.hex_b6.Thm_GlobalTheory_FlagFrame_isUnit_subGram_stepGram
import Theorems.hex_ad.hex_38.Thm_GlobalTheory_FlagFrame_form_gsVec_self
import Theorems.hex_4a.hex_62.Thm_GlobalTheory_FlagFrame_form_gsVec_single
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_FlagFrame_gsVec_eq_zero
import Theorems.hex_1c.hex_01.Thm_GlobalTheory_FlagFrame_form_gsVec_lt
import Theorems.hex_1a.hex_c6.Thm_GlobalTheory_FlagFrame_gradedGram_pos
import Theorems.hex_3b.hex_e0.Thm_GlobalTheory_FlagFrame_posDef_adaptedGram
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_FlagFrame_form_adapted
import Theorems.hex_28.hex_07.Thm_GlobalTheory_FlagFrame_mContDiffAt_orthLift
import Theorems.hex_c2.hex_b2.Thm_GlobalTheory_FlagFrame_mContDiffAt_quotGram
import Theorems.hex_e0.hex_4a.Thm_GlobalTheory_FlagFrame_gsFrame_col
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_a3.hex_29.Thm_GlobalTheory_HermFrame_form_smul_left
import Theorems.hex_d2.hex_5e.Thm_GlobalTheory_HermFrame_form_smul_right
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {Y : Set E} {π : E → ι → ℂ} {A : E → Matrix (Fin n) (Fin n) ℂ}
    (hH : IsPosFrame U H) (hA : IsFlagFamily Y U π A) :
    IsUnitaryFlagFrame Y H π A (gsFrame H π A) := by
  have hAd : ∀ y ∈ Y, MContDiffAt ∞ A y := fun y hy a b =>
    ((hA.hol_frame a b).restrict_scalars ℝ).contDiffAt (hA.isOpen.mem_nhds hy)
  have hHπ : ∀ y ∈ Y, MContDiffAt ∞ (fun x => H (π x)) y := fun y hy a b =>
    ((hH.smooth a b).contDiffAt (hH.isOpen.mem_nhds (hA.mapsTo hy))).comp y
      ((hA.hol_proj.restrict_scalars ℝ).contDiffAt (hA.isOpen.mem_nhds hy))
  have hG : ∀ y ∈ Y, MContDiffAt ∞ (adaptedGram H π A) y := fun y hy =>
    ((hAd y hy).transpose.mul (hHπ y hy)).mul (hAd y hy).conjTranspose.transpose
  have hS : ∀ y ∈ Y, ∀ i : Fin n,
      MContDiffAt ∞ (fun x => stepGram (adaptedGram H π A x) i) y :=
    fun y hy i => (hG y hy).submatrix _ _
  have hE : ∀ y ∈ Y, ∀ a i, ContDiffAt ℝ ∞ (fun x => gsFrame H π A x a i) y := by
    intro y hy a i
    have hP := posDef_adaptedGram hH hA hy
    have hu := isUnit_subGram_stepGram hP i
    have hL := mContDiffAt_orthLift (hS y hy i) hu
    have hw : ∀ b, ContDiffAt ℝ ∞ (fun x => gsVec (adaptedGram H π A x) i b) y := fun b => by
      simp only [gsVec, mulVec, dotProduct]
      exact ContDiffAt.sum fun c _ => contDiffAt_const.mul
        (ContDiffAt.sum fun u _ => (hL c u).mul contDiffAt_const)
    have hq : ContDiffAt ℝ ∞ (fun x => gradedGram (adaptedGram H π A x) i () ()) y :=
      mContDiffAt_quotGram (hS y hy i) hu () ()
    have hre : ContDiffAt ℝ ∞ (fun x => (gradedGram (adaptedGram H π A x) i () ()).re) y :=
      reCLM.contDiff.contDiffAt.comp y hq
    have hpos := (gradedGram_pos hP i).1
    have hd : ContDiffAt ℝ ∞
        (fun x => (((√(gradedGram (adaptedGram H π A x) i () ()).re)⁻¹ : ℝ) : ℂ)) y :=
      ofRealCLM.contDiff.contDiffAt.comp y
        ((hre.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne')
    simp only [gsFrame, of_apply, mulVec, dotProduct]
    exact hd.mul (ContDiffAt.sum fun b _ => (hAd y hy a b).mul (hw b))
  refine ⟨fun a b y hy => (hE y hy a b).contDiffWithinAt, fun y hy k l => ?_,
    fun y hy i => ?_, fun y hy i j hji => ?_⟩
  · have hP := posDef_adaptedGram hH hA hy
    rw [gsFrame_col, gsFrame_col, form_smul_left, form_smul_right, form_adapted]
    split_ifs with hkl
    · subst hkl
      rw [form_gsVec_self hP]
      obtain ⟨hpos, him⟩ := gradedGram_pos hP k
      set g := gradedGram (adaptedGram H π A y) k () ()
      set r := g.re
      have hge : g = (r : ℂ) := Complex.ext rfl (by simp [him])
      rw [conj_ofReal, hge, ← ofReal_mul, ← ofReal_mul]
      have : (√r)⁻¹ * ((√r)⁻¹ * r) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      exact_mod_cast this
    · rcases lt_or_gt_of_ne hkl with h | h
      · rw [← conj_form hP.isHermitian, form_gsVec_lt hP h, map_zero, mul_zero, mul_zero]
      · rw [form_gsVec_lt hP h, mul_zero, mul_zero]
  · rw [gsFrame_col]
    refine Submodule.smul_mem _ _ ?_
    have : A y *ᵥ gsVec (adaptedGram H π A y) i =
        ∑ b, gsVec (adaptedGram H π A y) i b • fun a => A y a b := by
      ext a; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun b _ => ?_
    rcases le_or_gt b i with hb | hb
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
    · rw [gsVec_eq_zero _ hb, zero_smul]; exact Submodule.zero_mem _
  · have hP := posDef_adaptedGram hH hA hy
    have hc : (fun a => A y a j) = A y *ᵥ Pi.single j 1 := by rw [mulVec_single_one]; rfl
    rw [gsFrame_col, form_smul_left, hc, form_adapted, form_gsVec_single hP hji, mul_zero]
end GlobalTheory.FlagFrame
