-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_4_2_robust_le_rho_adapt
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:09.16774+00:00
-- url     : https://prove2.me/submissions/fe53c9c4-ba2c-4415-9651-0c82b7cadab5

import Mathlib
import Definitions.hex_89.hex_54.Def_RobustPower_StochGap_SymmetricSets
import Definitions.hex_7c.hex_fe.Def_RobustPower_StochGap_Problems
import Definitions.hex_fb.hex_ca.Def_RobustPower_AdaptGap_Problems

open Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 4.2 (p. 25), corrected: if `range b ⊆ ℝᵐ₊` is symmetric, `bˡ`, `bʰ` are the attained
coordinatewise extrema (2.26) and `bˡ ≥ ρ • bʰ` for some `ρ ≥ 0`, then
`z_Rob(b) ≤ (2 / (1 + ρ)) · z_Adapt(b)`, provided all right-hand sides are zero, both stages are continuous
(`I₁ = I₂ = ∅`) or `2 / (1 + ρ)` is a natural number (`ρ = 0` or `ρ = 1`). -/
theorem solution {m n₁ n₂ : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (b : Ω → Fin m → ℝ) (hb : ∀ ω, 0 ≤ b ω)
    (I₁ : Set (Fin n₁)) (I₂ : Set (Fin n₂))
    (hsym : RobustPower.StochGap.IsSymmetric (Set.range b))
    (bl bh : Fin m → ℝ)
    (hbl : ∀ j, IsLeast (Set.range fun ω => b ω j) (bl j))
    (hbh : ∀ j, IsGreatest (Set.range fun ω => b ω j) (bh j))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρb : ρ • bh ≤ bl)
    (hscale : (∀ ω, b ω = 0) ∨ (I₁ = ∅ ∧ I₂ = ∅) ∨ ∃ k : ℕ, 2 / (1 + ρ) = (k : ℝ)) :
    RobustPower.StochGap.zRob A B b I₁ I₂ c d ≤
      ((2 / (1 + ρ) : ℝ) : EReal) * RobustPower.AdaptGap.zAdapt A B b c (fun _ => d) I₁ I₂ := by
        obtain ⟨u, ⟨ω₀, hω₀⟩, hu⟩ := hsym
        have h1ρ : 0 < 1 + ρ := by linarith
        have hk : 0 < 2 / (1 + ρ) := div_pos (by norm_num) h1ρ
        have hkE : (0 : EReal) ≤ ((2 / (1 + ρ) : ℝ) : EReal) := EReal.coe_nonneg.2 hk.le
        -- every scenario is dominated by k • u
        have key : ∀ ω j, b ω j ≤ 2 / (1 + ρ) * u j := by
          intro ω j
          obtain ⟨ω1, hω1⟩ := (hbh j).1
          have hmem : u - (b ω1 - u) ∈ Set.range b := by
            have := (hu (b ω1 - u)).1 (by simp)
            exact this
          obtain ⟨ω2, hω2⟩ := hmem
          have h2 : bl j ≤ b ω2 j := (hbl j).2 ⟨ω2, rfl⟩
          rw [hω2] at h2
          simp only [Pi.sub_apply] at h2
          have h3 : ρ * bh j ≤ bl j := by simpa using hρb j
          have h4 : b ω j ≤ bh j := (hbh j).2 ⟨ω, rfl⟩
          have hω1' : b ω1 j = bh j := hω1
          rw [hω1'] at h2
          rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]
          nlinarith
        have hrob : ∀ (X : Fin n₁ → ℝ) (Y : Fin n₂ → ℝ),
            RobustPower.StochGap.RobFeasible A B b I₁ I₂ X Y →
            RobustPower.StochGap.zRob A B b I₁ I₂ c d ≤ ((c ⬝ᵥ X + d ⬝ᵥ Y : ℝ) : EReal) := by
          intro X Y h
          unfold RobustPower.StochGap.zRob
          exact (iInf_le _ X).trans ((iInf_le _ Y).trans (iInf_le _ h))
        have hbound : ∀ (x : Fin n₁ → ℝ) (y : Ω → Fin n₂ → ℝ),
            RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y →
            RobustPower.StochGap.zRob A B b I₁ I₂ c d ≤
              ((2 / (1 + ρ) : ℝ) : EReal) * RobustPower.AdaptGap.adaptCost c (fun _ => d) x y := by
          intro x y ⟨hx, hy⟩
          have hcx : (0 : EReal) ≤ ((c ⬝ᵥ x : ℝ) : EReal) :=
            EReal.coe_nonneg.2 (dotProduct_nonneg_of_nonneg hc hx.1)
          have hsup : ((d ⬝ᵥ y ω₀ : ℝ) : EReal) ≤ ⨆ ω, ((d ⬝ᵥ y ω : ℝ) : EReal) :=
            le_iSup (fun ω => ((d ⬝ᵥ y ω : ℝ) : EReal)) ω₀
          rcases hscale with h0 | hI | ⟨kn, hkn⟩
          · have hfeas : RobustPower.StochGap.RobFeasible A B b I₁ I₂ 0 0 := by
              refine ⟨⟨le_refl _, fun i _ => ⟨0, by simp⟩⟩, ⟨le_refl _, fun i _ => ⟨0, by simp⟩⟩, ?_⟩
              intro ω
              rw [h0 ω]; simp
            have hz : RobustPower.StochGap.zRob A B b I₁ I₂ c d ≤ 0 := by
              simpa using hrob 0 0 hfeas
            refine hz.trans (mul_nonneg hkE ?_)
            unfold RobustPower.AdaptGap.adaptCost
            have hdy : (0 : EReal) ≤ ((d ⬝ᵥ y ω₀ : ℝ) : EReal) :=
              EReal.coe_nonneg.2 (dotProduct_nonneg_of_nonneg hd (hy ω₀).1.1)
            exact add_nonneg hcx (hdy.trans hsup)
          all_goals
            set k := 2 / (1 + ρ) with hkdef
            have hint : ∀ {n : ℕ} (I : Set (Fin n)) (v : Fin n → ℝ),
                (I = ∅ ∨ ∃ kn : ℕ, k = kn) →
                v ∈ RobustPower.StochGap.mixedIntDomain I →
                k • v ∈ RobustPower.StochGap.mixedIntDomain I := by
              intro n I v hI' hv
              refine ⟨smul_nonneg hk.le hv.1, fun i hi => ?_⟩
              rcases hI' with hI' | ⟨kn', hkn'⟩
              · rw [hI'] at hi; exact absurd hi (Set.notMem_empty i)
              · obtain ⟨z, hz⟩ := hv.2 i hi
                exact ⟨kn' * z, by simp [hkn', hz]⟩
            have hfeas : RobustPower.StochGap.RobFeasible A B b I₁ I₂ (k • x) (k • y ω₀) := by
              refine ⟨hint I₁ x ?_ hx, hint I₂ (y ω₀) ?_ (hy ω₀).1, ?_⟩
              · first | exact Or.inl hI.1 | exact Or.inr ⟨kn, hkn⟩
              · first | exact Or.inl hI.2 | exact Or.inr ⟨kn, hkn⟩
              · intro ω j
                have h1 := key ω j
                have h2 := (hy ω₀).2 j
                rw [hω₀] at h2
                rw [mulVec_smul, mulVec_smul]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have h3 : k * u j ≤ k * ((A *ᵥ x) j + (B *ᵥ y ω₀) j) :=
                  mul_le_mul_of_nonneg_left (by simpa using h2) hk.le
                linarith
            refine (hrob _ _ hfeas).trans ?_
            rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add, EReal.coe_mul,
              EReal.coe_add]
            unfold RobustPower.AdaptGap.adaptCost
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup) hkE
        have hkt : ((2 / (1 + ρ) : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
        have hkb : ((2 / (1 + ρ) : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
        have hk0 : ((2 / (1 + ρ) : ℝ) : EReal) ≠ 0 := by
          rw [Ne, EReal.coe_eq_zero]; exact hk.ne'
        have hdiv : RobustPower.StochGap.zRob A B b I₁ I₂ c d / ((2 / (1 + ρ) : ℝ) : EReal) ≤
            RobustPower.AdaptGap.zAdapt A B b c (fun _ => d) I₁ I₂ := by
          unfold RobustPower.AdaptGap.zAdapt
          refine le_iInf fun x => le_iInf fun y => le_iInf fun h => ?_
          have := EReal.div_le_div_right_of_nonneg hkE (hbound x y h)
          rwa [mul_comm, ← EReal.mul_div_right, EReal.div_mul_cancel hkb hkt hk0] at this
        calc RobustPower.StochGap.zRob A B b I₁ I₂ c d
            = ((2 / (1 + ρ) : ℝ) : EReal) *
                (RobustPower.StochGap.zRob A B b I₁ I₂ c d / ((2 / (1 + ρ) : ℝ) : EReal)) :=
              (EReal.mul_div_cancel hkb hkt hk0).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiv hkE
