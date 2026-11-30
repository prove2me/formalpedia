-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_4_1_robust_le_two_adapt
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:51.136326+00:00
-- url     : https://prove2.me/submissions/9b6b651c-ae8b-46d0-8868-ebd6dc43297f

import Mathlib
import Definitions.hex_89.hex_54.Def_RobustPower_StochGap_SymmetricSets
import Definitions.hex_7c.hex_fe.Def_RobustPower_StochGap_Problems
import Definitions.hex_fb.hex_ca.Def_RobustPower_AdaptGap_Problems

open Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 4.1 (p. 24): if the right-hand-side uncertainty set `range b ⊆ ℝᵐ₊` is symmetric,
then `z_Rob(b) ≤ 2 · z_Adapt(b)`, with integer coordinates `I₁`, `I₂` allowed in both stages.
`z_Adapt(b)` is the adaptive value (1.3), i.e. `AdaptGap.zAdapt` with the constant cost
`d(ω) = d`. -/
theorem solution {m n₁ n₂ : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (b : Ω → Fin m → ℝ) (hb : ∀ ω, 0 ≤ b ω)
    (I₁ : Set (Fin n₁)) (I₂ : Set (Fin n₂))
    (hsym : RobustPower.StochGap.IsSymmetric (Set.range b)) :
    RobustPower.StochGap.zRob A B b I₁ I₂ c d ≤
      2 * RobustPower.AdaptGap.zAdapt A B b c (fun _ => d) I₁ I₂ := by
        obtain ⟨u, ⟨ω₀, hω₀⟩, hu⟩ := hsym
        -- every scenario is bounded by 2u
        have hbound : ∀ ω, b ω ≤ (2 : ℝ) • b ω₀ := by
          intro ω
          have h1 : u + (b ω - u) ∈ Set.range b := ⟨ω, by abel⟩
          obtain ⟨ω', hω'⟩ := (hu (b ω - u)).1 h1
          have h2 := hb ω'
          rw [hω'] at h2
          intro i
          have := h2 i
          simp only [Pi.zero_apply, Pi.sub_apply] at this
          simp only [Pi.smul_apply, smul_eq_mul, hω₀]
          linarith
        have h2pos : (0 : EReal) < 2 := by norm_num
        have h2top : (2 : EReal) ≠ ⊤ := by decide
        rw [← EReal.div_le_iff_le_mul h2pos h2top]
        unfold RobustPower.AdaptGap.zAdapt
        refine le_iInf fun x => le_iInf fun y => le_iInf fun hf => ?_
        rw [EReal.div_le_iff_le_mul h2pos h2top]
        obtain ⟨hx, hy⟩ := hf
        obtain ⟨hy0, hby0⟩ := hy ω₀
        have hmix : ∀ {k : ℕ} (I : Set (Fin k)) (v : Fin k → ℝ), v ∈ mixedIntDomain I →
            (2 : ℝ) • v ∈ mixedIntDomain I := by
          intro k I v ⟨hv0, hvI⟩
          refine ⟨smul_nonneg (by norm_num) hv0, fun i hi => ?_⟩
          obtain ⟨z, hz⟩ := hvI i hi
          exact ⟨2 * z, by simp [hz]⟩
        have hfeas : RobFeasible A B b I₁ I₂ ((2 : ℝ) • x) ((2 : ℝ) • y ω₀) := by
          refine ⟨hmix I₁ x hx, hmix I₂ (y ω₀) hy0, fun ω => ?_⟩
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add]
          exact (hbound ω).trans (smul_le_smul_of_nonneg_left hby0 (by norm_num))
        have hle1 : zRob A B b I₁ I₂ c d ≤
            ((c ⬝ᵥ ((2 : ℝ) • x) + d ⬝ᵥ ((2 : ℝ) • y ω₀) : ℝ) : EReal) :=
          iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hfeas le_rfl))
        have heq : ((c ⬝ᵥ ((2 : ℝ) • x) + d ⬝ᵥ ((2 : ℝ) • y ω₀) : ℝ) : EReal) =
            2 * (((c ⬝ᵥ x : ℝ) : EReal) + ((d ⬝ᵥ y ω₀ : ℝ) : EReal)) := by
          rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add,
            EReal.coe_mul, EReal.coe_add]
          rfl
        have hle2 : ((c ⬝ᵥ x : ℝ) : EReal) + ((d ⬝ᵥ y ω₀ : ℝ) : EReal) ≤
            RobustPower.AdaptGap.adaptCost c (fun _ => d) x y := by
          unfold RobustPower.AdaptGap.adaptCost
          gcongr
          exact le_iSup (fun ω => ((d ⬝ᵥ y ω : ℝ) : EReal)) ω₀
        calc zRob A B b I₁ I₂ c d ≤ _ := hle1
          _ = _ := heq
          _ ≤ _ := mul_le_mul_of_nonneg_left hle2 h2pos.le
