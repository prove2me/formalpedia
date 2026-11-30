-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_5_2_robust_le_rho_four_adapt
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:46.43714+00:00
-- url     : https://prove2.me/submissions/249f7602-f515-45fe-8545-ea8f73ab794e

import Mathlib
import Definitions.hex_89.hex_54.Def_RobustPower_StochGap_SymmetricSets
import Definitions.hex_fb.hex_ca.Def_RobustPower_AdaptGap_Problems

open Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 5.2 (p. 29): if the paired uncertainty set `I_{(b,d)}(Ω) ⊆ ℝ^{m+n₂}₊` is symmetric,
`bˡ, bʰ, dˡ, dʰ` are its attained coordinatewise minima and maxima, and `bˡ ≥ ρ • bʰ`,
`dˡ ≥ ρ • dʰ` for some `ρ ≥ 0`, then `z_Rob(b, d) ≤ (4 / (1 + ρ)) · z_Adapt(b, d)`, with
integer coordinates `I₁`, `I₂` allowed in both stages. -/
theorem solution {m n₁ n₂ : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Ω → Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Ω → Fin n₂ → ℝ)
    (I₁ : Set (Fin n₁)) (I₂ : Set (Fin n₂))
    (hc : 0 ≤ c) (hb : ∀ ω, 0 ≤ b ω) (hd : ∀ ω, 0 ≤ d ω)
    (hsym : RobustPower.StochGap.IsSymmetric (RobustPower.AdaptGap.scenarioSet b d))
    (bl bh : Fin m → ℝ) (dl dh : Fin n₂ → ℝ)
    (hbl : ∀ j, IsLeast (Set.range fun ω => b ω j) (bl j))
    (hbh : ∀ j, IsGreatest (Set.range fun ω => b ω j) (bh j))
    (hdl : ∀ j, IsLeast (Set.range fun ω => d ω j) (dl j))
    (hdh : ∀ j, IsGreatest (Set.range fun ω => d ω j) (dh j))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρb : ρ • bh ≤ bl) (hρd : ρ • dh ≤ dl) :
    RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤
      ((4 / (1 + ρ) : ℝ) : EReal) * RobustPower.AdaptGap.zAdapt A B b c d I₁ I₂ := by
        classical
        rcases hsym with ⟨u, hu, hs⟩
        rcases hu with ⟨ω₀, rfl⟩
        let : Nonempty Ω := ⟨ω₀⟩
        have hden : 0 < 1 + ρ := by linarith
        let k : ℝ := 4 / (1 + ρ)
        have hk : 0 < k := div_pos (by norm_num) hden
        have hnonneg : 0 ≤ RobustPower.AdaptGap.zAdapt A B b c d I₁ I₂ := by
          unfold RobustPower.AdaptGap.zAdapt
          refine le_iInf fun x => le_iInf fun y => le_iInf fun hf => ?_
          unfold RobustPower.AdaptGap.adaptCost
          apply add_nonneg
          · exact EReal.coe_nonneg.mpr (dotProduct_nonneg_of_nonneg hc hf.1.1)
          · exact le_trans (EReal.coe_nonneg.mpr
              (dotProduct_nonneg_of_nonneg (hd ω₀) (hf.2 ω₀).1.1)) (le_iSup (fun ω => ((d ω ⬝ᵥ y ω : ℝ) : EReal)) ω₀)
        by_cases hr : ρ ≤ 1
        · have hreflect (ω : Ω) : ∃ ω' : Ω,
              (b ω', d ω') = (b ω₀, d ω₀) - ((b ω, d ω) - (b ω₀, d ω₀)) := by
            apply (hs ((b ω, d ω) - (b ω₀, d ω₀))).mp
            simpa only [add_sub_cancel] using
              (show (b ω, d ω) ∈ RobustPower.AdaptGap.scenarioSet b d from ⟨ω, rfl⟩)
          have hbcenter : ∀ ω, b ω ≤ b ω₀ + b ω₀ := by
            intro ω j
            obtain ⟨ω', heq⟩ := hreflect ω
            have he := congrArg (fun v : (Fin m → ℝ) × (Fin n₂ → ℝ) => v.1 j) heq
            change b ω' j = b ω₀ j - (b ω j - b ω₀ j) at he
            have hn : 0 ≤ b ω' j := hb ω' j
            change b ω j ≤ b ω₀ j + b ω₀ j
            linarith
          have hdcenter : ∀ ω, d ω + d ω ≤ k • d ω₀ := by
            intro ω j
            obtain ⟨ω', heq⟩ := hreflect ω
            have he := congrArg (fun v : (Fin m → ℝ) × (Fin n₂ → ℝ) => v.2 j) heq
            change d ω' j = d ω₀ j - (d ω j - d ω₀ j) at he
            have hl := (hdl j).2 (show d ω' j ∈ Set.range (fun ω => d ω j) from ⟨ω', rfl⟩)
            have hh := (hdh j).2 (show d ω j ∈ Set.range (fun ω => d ω j) from ⟨ω, rfl⟩)
            have hp : ρ * dh j ≤ dl j := hρd j
            have hp' : ρ * d ω j ≤ ρ * dh j := mul_le_mul_of_nonneg_left hh hρ
            change d ω j + d ω j ≤ k * d ω₀ j
            dsimp [k]
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hden).2
            nlinarith
          have htwo : 2 ≤ k := by
            dsimp [k]
            apply (le_div_iff₀ hden).2
            linarith
          have hdouble {n : ℕ} (I : Set (Fin n)) (v : Fin n → ℝ)
              (hv : v ∈ RobustPower.StochGap.mixedIntDomain I) :
              v + v ∈ RobustPower.StochGap.mixedIntDomain I := by
            refine ⟨add_nonneg hv.1 hv.1, ?_⟩
            intro i hi
            obtain ⟨z, hz⟩ := hv.2 i hi
            exact ⟨z + z, by simp [hz]⟩
          have hbound : ∀ (x : Fin n₁ → ℝ) (y : Ω → Fin n₂ → ℝ),
              RobustPower.AdaptGap.AdaptFeasible A B b I₁ I₂ x y →
              RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤
                (k : EReal) * RobustPower.AdaptGap.adaptCost c d x y := by
            intro x y hf
            have hrob : RobustPower.StochGap.RobFeasible A B b I₁ I₂
                (x + x) (y ω₀ + y ω₀) := by
              refine ⟨hdouble I₁ x hf.1, hdouble I₂ (y ω₀) (hf.2 ω₀).1, ?_⟩
              intro ω
              rw [Matrix.mulVec_add, Matrix.mulVec_add]
              calc
                b ω ≤ b ω₀ + b ω₀ := hbcenter ω
                _ ≤ (A *ᵥ x + B *ᵥ y ω₀) + (A *ᵥ x + B *ᵥ y ω₀) :=
                  add_le_add (hf.2 ω₀).2 (hf.2 ω₀).2
                _ = _ := by abel
            have hcx : 0 ≤ c ⬝ᵥ x := dotProduct_nonneg_of_nonneg hc hf.1.1
            have hcost : RobustPower.AdaptGap.robCost c d (x + x) (y ω₀ + y ω₀) ≤
                ((k * (c ⬝ᵥ x + d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal) := by
              unfold RobustPower.AdaptGap.robCost
              have hsup : (⨆ ω, ((d ω ⬝ᵥ (y ω₀ + y ω₀) : ℝ) : EReal)) ≤
                  ((k * (d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal) := by
                refine iSup_le fun ω => EReal.coe_le_coe_iff.mpr ?_
                calc
                  d ω ⬝ᵥ (y ω₀ + y ω₀) = (d ω + d ω) ⬝ᵥ y ω₀ := by
                    rw [dotProduct_add, add_dotProduct]
                  _ ≤ (k • d ω₀) ⬝ᵥ y ω₀ :=
                    dotProduct_le_dotProduct_of_nonneg_right (hdcenter ω) (hf.2 ω₀).1.1
                  _ = _ := by simp only [smul_dotProduct, smul_eq_mul]
              calc
                _ ≤ ((c ⬝ᵥ (x + x) : ℝ) : EReal) +
                    ((k * (d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal) := add_le_add le_rfl hsup
                _ = ((c ⬝ᵥ (x + x) + k * (d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal) :=
                  (EReal.coe_add _ _).symm
                _ ≤ _ := by
                  apply EReal.coe_le_coe_iff.mpr
                  rw [dotProduct_add]
                  nlinarith
            unfold RobustPower.AdaptGap.zRob
            calc
              (⨅ (x' : Fin n₁ → ℝ) (y' : Fin n₂ → ℝ)
                  (_ : RobustPower.StochGap.RobFeasible A B b I₁ I₂ x' y'),
                  RobustPower.AdaptGap.robCost c d x' y') ≤
                  RobustPower.AdaptGap.robCost c d (x + x) (y ω₀ + y ω₀) := by
                apply iInf_le_of_le (x + x)
                apply iInf_le_of_le (y ω₀ + y ω₀)
                exact iInf_le _ hrob
              _ ≤ ((k * (c ⬝ᵥ x + d ω₀ ⬝ᵥ y ω₀) : ℝ) : EReal) := hcost
              _ = (k : EReal) * ((c ⬝ᵥ x + d ω₀ ⬝ᵥ y ω₀ : ℝ) : EReal) := EReal.coe_mul _ _
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr hk.le)
                unfold RobustPower.AdaptGap.adaptCost
                rw [EReal.coe_add]
                exact add_le_add le_rfl (le_iSup (fun ω => ((d ω ⬝ᵥ y ω : ℝ) : EReal)) ω₀)
          have hinv : 0 ≤ ((k⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (inv_nonneg.mpr hk.le)
          have hcancel (v : EReal) : ((k⁻¹ : ℝ) : EReal) * ((k : EReal) * v) = v := by
            rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hk.ne', EReal.coe_one, one_mul]
          have hlow : ((k⁻¹ : ℝ) : EReal) * RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤
              RobustPower.AdaptGap.zAdapt A B b c d I₁ I₂ := by
            unfold RobustPower.AdaptGap.zAdapt
            refine le_iInf fun x => le_iInf fun y => le_iInf fun hf => ?_
            have hh := mul_le_mul_of_nonneg_left (hbound x y hf) hinv
            rwa [hcancel] at hh
          have hh := mul_le_mul_of_nonneg_left hlow (EReal.coe_nonneg.mpr hk.le)
          have hcancel' (v : EReal) : (k : EReal) * (((k⁻¹ : ℝ) : EReal) * v) = v := by
            rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hk.ne', EReal.coe_one, one_mul]
          simpa only [hcancel', k] using hh
        · have hbzero : ∀ ω, b ω = 0 := by
            intro ω
            funext j
            have hl := (hbl j).2 (show b ω j ∈ Set.range (fun ω => b ω j) from ⟨ω, rfl⟩)
            have hh := (hbh j).2 (show b ω j ∈ Set.range (fun ω => b ω j) from ⟨ω, rfl⟩)
            have hp : ρ * bh j ≤ bl j := hρb j
            have hn : 0 ≤ b ω j := hb ω j
            have hrt : 1 < ρ := lt_of_not_ge hr
            change b ω j = 0
            nlinarith
          have hz {n : ℕ} (I : Set (Fin n)) :
              (0 : Fin n → ℝ) ∈ RobustPower.StochGap.mixedIntDomain I := by
            exact ⟨le_rfl, fun i hi => ⟨0, by simp⟩⟩
          have hrob : RobustPower.StochGap.RobFeasible A B b I₁ I₂ 0 0 := by
            refine ⟨hz I₁, hz I₂, ?_⟩
            intro ω
            simp [hbzero ω]
          have hzero : RobustPower.AdaptGap.zRob A B b c d I₁ I₂ ≤ 0 := by
            unfold RobustPower.AdaptGap.zRob
            calc
              (⨅ (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
                  (_ : RobustPower.StochGap.RobFeasible A B b I₁ I₂ x y),
                  RobustPower.AdaptGap.robCost c d x y) ≤
                  RobustPower.AdaptGap.robCost c d 0 0 := by
                apply iInf_le_of_le (0 : Fin n₁ → ℝ)
                apply iInf_le_of_le (0 : Fin n₂ → ℝ)
                exact iInf_le _ hrob
              _ = 0 := by simp [RobustPower.AdaptGap.robCost]
          exact hzero.trans (EReal.mul_nonneg (EReal.coe_nonneg.mpr hk.le) hnonneg)
