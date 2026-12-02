-- Prove2me | solution 1 for GlobalTheory.FlatRigidity.rigidity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:18:26.094578+00:00
-- url     : https://prove2.me/submissions/9598262f-c654-43fb-892e-c3d342d62506

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Theorems.hex_7e.hex_4e.Thm_GlobalTheory_FlatRigidity_transl_transl
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_FlatRigidity_transl_mem
import Theorems.hex_90.hex_93.Thm_GlobalTheory_FlatRigidity_differentiableOn_transl
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_FlatRigidity_differentiableOn_thF
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_FlatRigidity_thF_ne
import Theorems.hex_48.hex_b1.Thm_GlobalTheory_FlatRigidity_thF_transl
import Theorems.hex_2b.hex_fa.Thm_GlobalTheory_FlatRigidity_nonempty_of_sc
import Theorems.hex_37.hex_c3.Thm_GlobalTheory_FlatRigidity_normal_form
import Theorems.hex_f8.hex_42.Thm_GlobalTheory_FlatRigidity_kappa_add
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_T_lattice_character_eq_exp_riemann_form
import Theorems.hex_1d.hex_9d.Thm_GlobalTheory_T_theta_metric_translation_invariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatRigidity
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → RigidityProps B τ := by
  intro g E _ _ _ B τ hτ hB M hM _ j₁ j₂ h₁ h₂ hj₁ hh₁ hc₁ hj₂ hh₂ hc₂
  obtain ⟨φ₁, κ₁, hi₁, hs₁, hn₁⟩ := normal_form hτ hB hj₁ hh₁ hc₁
  obtain ⟨φ₂, κ₂, hi₂, hs₂, hn₂⟩ := normal_form hτ hB hj₂ hh₂ hc₂
  obtain ⟨b₀, hb₀⟩ := nonempty_of_sc hB
  have hP₀ : ((b₀, 0) : Pt E g) ∈ cov B g := ⟨hb₀, Set.mem_univ _⟩
  have hne : ∀ l ∈ M, κ₂ l ≠ 0 := fun l hl h0 => by simpa [h0] using hn₂ l hl
  set χ : Fl g → ℂ := fun l => κ₁ l / κ₂ l with hχ
  have hχ1 : ∀ l ∈ M, ‖χ l‖ = 1 := fun l hl => by simp [hχ, norm_div, hn₁ l hl, hn₂ l hl]
  have hχm : ∀ l ∈ M, ∀ l' ∈ M, χ (l + l') = χ l * χ l' := by
    intro l hl l' hl'
    have e1 := kappa_add hj₁ hi₁ hl hl' hP₀
    have e2 := kappa_add hj₂ hi₂ hl hl' hP₀
    set T := thF τ (l + l') ((b₀, 0) : Pt E g)
    set X := thF τ l (transl τ l' ((b₀, 0) : Pt E g)) * thF τ l' ((b₀, 0) : Pt E g)
    have hT : T ≠ 0 := thF_ne _ _ _
    have hX : X ≠ 0 := mul_ne_zero (thF_ne _ _ _) (thF_ne _ _ _)
    have e1' : κ₁ (l + l') = κ₁ l * κ₁ l' * X / T := by
      field_simp; linear_combination e1
    have e2' : κ₂ (l + l') = κ₂ l * κ₂ l' * X / T := by
      field_simp; linear_combination e2
    simp only [hχ, e1', e2']
    field_simp [hne l hl, hne l' hl']
  obtain ⟨x, hx⟩ := GlobalTheory.T.lattice_character_eq_exp_riemann_form hM χ hχ1 hχm
  refine ⟨x, fun P => φ₂ P * thF τ x P / φ₁ (transl τ x P), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [div_eq_mul_inv]
    exact (hi₂.1.mul (differentiableOn_thF hτ x)).mul
      ((hi₁.1.comp (differentiableOn_transl hτ x) fun P hP => transl_mem τ x hP).inv
        fun P hP => hi₁.2.1 _ (transl_mem τ x hP))
  · intro P hP
    exact div_ne_zero (mul_ne_zero (hi₂.2.1 P hP) (thF_ne _ _ _)) (hi₁.2.1 _ (transl_mem τ x hP))
  · intro l hl P hP
    simp only [translPullFactor]
    have A := hi₂.2.2 l hl P hP
    have Bf := hi₁.2.2 l hl (transl τ x P) (transl_mem τ x hP)
    have Cf := thF_transl (τ := τ) x l P (hτ.2.2 P.1 hP.1).1
    have Df := hx l hl
    simp only at A Bf
    simp only [hχ] at Df
    have hcomm : transl τ x (transl τ l P) = transl τ l (transl τ x P) := by
      rw [transl_transl, transl_transl, add_comm]
    rw [hcomm]
    have hV := hi₁.2.1 _ (transl_mem τ x hP)
    have hW := hi₁.2.1 _ (transl_mem τ l (transl_mem τ x hP))
    have hk1 : κ₁ l = κ₂ l * Complex.exp (2 * π * Complex.I * riem x l) := by
      rw [← Df]; field_simp [hne l hl]
    rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff hW hV]
    first
      | linear_combination (thF τ x (transl τ l P) * φ₁ (transl τ x P)) * A + κ₂ l * φ₂ P * φ₁ (transl τ x P) * Cf - φ₂ P * thF τ x P * Bf - φ₂ P * thF τ x P * thF τ l (transl τ x P) * φ₁ (transl τ x P) * hk1
      | linear_combination -((thF τ x (transl τ l P) * φ₁ (transl τ x P)) * A + κ₂ l * φ₂ P * φ₁ (transl τ x P) * Cf - φ₂ P * thF τ x P * Bf - φ₂ P * thF τ x P * thF τ l (transl τ x P) * φ₁ (transl τ x P) * hk1)
  · intro P hP
    have e1 := hs₁ _ (transl_mem τ x hP)
    have e2 := hs₂ P hP
    have e3 := GlobalTheory.T.theta_metric_translation_invariant hτ x P hP
    change thM τ (transl τ x P) * ‖thF τ x P‖ ^ 2 = thM τ P at e3
    have hV := norm_pos_iff.2 (hi₁.2.1 _ (transl_mem τ x hP))
    show h₁ (transl τ x P) * ‖φ₂ P * thF τ x P / φ₁ (transl τ x P)‖ ^ 2 = h₂ P
    rw [← e1, ← e2, norm_div, norm_mul, div_pow, mul_pow]
    field_simp
    linear_combination ‖φ₂ P‖ ^ 2 * e3
end GlobalTheory.FlatRigidity
