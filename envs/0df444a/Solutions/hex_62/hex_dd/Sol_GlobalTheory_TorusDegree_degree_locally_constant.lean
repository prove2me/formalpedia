-- Prove2me | solution 1 for GlobalTheory.TorusDegree.degree_locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:01.317584+00:00
-- url     : https://prove2.me/submissions/6b21e5ab-a7a3-4490-8fed-9133229bd507

import Mathlib
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimit
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_TorusDegree_exists_log_on_square
import Theorems.hex_b2.hex_06.Thm_GlobalTheory_TorusDegree_continuousAt_side
import Theorems.hex_e9.hex_33.Thm_GlobalTheory_TorusDegree_eventually_eq_of_exp_eq_one
import Theorems.hex_d5.hex_c8.Thm_GlobalTheory_T_nonvanishing_section_quotient_limit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.TorusDegree
namespace GlobalTheory.TorusDegree
theorem _root_.solution : ∀ (B : Type) [TopologicalSpace B] (b₀ : B) (J : Type) (O : J → Set (B × ℝ × ℝ)) (s : J → B × ℝ × ℝ → ℂ) (α β : B × ℝ × ℝ → ℂ), (∀ i, IsOpen (O i)) → (∀ q, ∃ i, q ∈ O i) → (∀ i b x y, ((b, x + 1, y) ∈ O i ↔ (b, x, y) ∈ O i) ∧ ((b, x, y + 1) ∈ O i ↔ (b, x, y) ∈ O i)) → (∀ i, ∀ q ∈ O i, s i q ≠ 0) → (∀ i b, ContinuousOn (fun v : ℝ × ℝ => s i (b, v)) {v | (b, v) ∈ O i}) → (∀ i j, ContinuousOn (fun q => s i q / s j q) (O i ∩ O j)) → (∀ b, Continuous (fun v : ℝ × ℝ => α (b, v)) ∧ Continuous (fun v : ℝ × ℝ => β (b, v))) → (∀ i b x y, (b, x, y) ∈ O i → s i (b, x, y) = Complex.exp (α (b, x, y)) * s i (b, x + 1, y) ∧ s i (b, x, y) = Complex.exp (β (b, x, y)) * s i (b, x, y + 1)) → ∀ᶠ b in nhds b₀, α (b, 0, 1) - α (b, 0, 0) - (β (b, 1, 0) - β (b, 0, 0)) = α (b₀, 0, 1) - α (b₀, 0, 0) - (β (b₀, 1, 0) - β (b₀, 0, 0)) := by
  intro B _ b₀ J O s α β hO hcov hper hs0 hsc hsq hαβ hco
  obtain ⟨V, hV, r, hr0, hr⟩ := GlobalTheory.T.nonvanishing_section_quotient_limit B b₀ J O s (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (isCompact_Icc.prod isCompact_Icc) hO hcov hs0 (fun i => hsc i b₀) hsq
  have hlog : ∀ b, ∃ g : ℝ × ℝ → ℂ, b ∈ V → Continuous g ∧
      ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Complex.exp (g v) = r (b, v) := by
    intro b
    by_cases hb : b ∈ V
    swap
    · exact ⟨0, fun h => absurd h hb⟩
    have hc : ContinuousOn (fun v => r (b, v)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      refine continuousOn_of_locally_continuousOn fun v hv => ?_
      obtain ⟨i, hi⟩ := hcov (b, v)
      have c₀ : Continuous (fun v : ℝ × ℝ => (b, v)) := continuous_const.prodMk continuous_id
      refine ⟨{v | (b, v) ∈ O i}, (hO i).preimage c₀, hi, ?_⟩
      have m₀ : MapsTo (fun v : ℝ × ℝ => (b, v))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ {v | (b, v) ∈ O i})
          (O i ∩ V ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := fun z hz => ⟨hz.2, hb, hz.1⟩
      have h := ((hr i).comp c₀.continuousOn m₀).div ((hsc i b).mono inter_subset_right)
        (fun z hz => hs0 i _ hz.2)
      refine h.congr fun z hz => ?_
      have n₁ : s i (b, z) ≠ 0 := hs0 i _ hz.2
      simp only [Function.comp, Pi.div_apply]
      field_simp
    obtain ⟨g, hg⟩ := exists_log_on_square _ hc (fun v hv => hr0 (b, v) ⟨hb, hv⟩)
    exact ⟨g, fun _ => hg⟩
  choose γ hγ using hlog
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha := continuousAt_side b₀ O s _ V hV r hr0 hr hO hcov hs0 γ (fun b hb => (hγ b hb).1)
    (fun b hb => (hγ b hb).2) (fun t => (0, t)) (fun t => (1, t)) (by fun_prop) (by fun_prop)
    (fun t ht => ⟨h0, ht⟩) (fun t ht => ⟨h1, ht⟩) α (fun b => (hαβ b).1)
    (fun i b t h => by simpa using (hper i b 0 t).1.2 h)
    (fun i b t h => by simpa using (hco i b 0 t h).1)
  have hb := continuousAt_side b₀ O s _ V hV r hr0 hr hO hcov hs0 γ (fun b hb => (hγ b hb).1)
    (fun b hb => (hγ b hb).2) (fun t => (t, 0)) (fun t => (t, 1)) (by fun_prop) (by fun_prop)
    (fun t ht => ⟨ht, h0⟩) (fun t ht => ⟨ht, h1⟩) β (fun b => (hαβ b).2)
    (fun i b t h => by simpa using (hper i b t 0).2.2 h)
    (fun i b t h => by simpa using (hco i b t 0 h).2)
  refine eventually_eq_of_exp_eq_one b₀
    (fun b => α (b, 0, 1) - α (b, 0, 0) - (β (b, 1, 0) - β (b, 0, 0))) ?_ ?_
  · convert ha.sub hb using 2 with b
    simp only [Pi.sub_apply]
    ring
  · intro b
    obtain ⟨i, hi⟩ := hcov (b, 0, 0)
    have h10 : (b, (1 : ℝ), (0 : ℝ)) ∈ O i := by simpa using (hper i b 0 0).1.2 hi
    have h01 : (b, (0 : ℝ), (1 : ℝ)) ∈ O i := by simpa using (hper i b 0 0).2.2 hi
    have h11 : (b, (1 : ℝ), (1 : ℝ)) ∈ O i := by simpa using (hper i b 0 1).1.2 h01
    have e₁ := (hco i b 0 0 hi).1
    have e₂ := (hco i b 0 0 hi).2
    have e₃ := (hco i b 0 1 h01).1
    have e₄ := (hco i b 1 0 h10).2
    simp only [zero_add] at e₁ e₂ e₃ e₄
    have n₁ := hs0 i _ h11
    have key : Complex.exp (α (b, 0, 0)) * Complex.exp (β (b, 1, 0))
        = Complex.exp (β (b, 0, 0)) * Complex.exp (α (b, 0, 1)) := by
      apply mul_right_cancel₀ n₁
      rw [mul_assoc, ← e₄, ← e₁, mul_assoc, ← e₃, ← e₂]
    simp only [Complex.exp_sub]
    have := Complex.exp_ne_zero (α (b, 0, 0))
    have := Complex.exp_ne_zero (β (b, 1, 0))
    have := Complex.exp_ne_zero (β (b, 0, 0))
    field_simp
    linear_combination -key
end GlobalTheory.TorusDegree
