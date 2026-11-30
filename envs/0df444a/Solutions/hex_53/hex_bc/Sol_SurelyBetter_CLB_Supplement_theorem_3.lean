-- Prove2me | solution 1 for SurelyBetter.CLB.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:57.495166+00:00
-- url     : https://prove2.me/submissions/831dfc68-5f72-4ce3-84c6-dbff28e87493

import Mathlib
import Definitions.hex_5e.hex_01.Def_Supermodularity_Lattices_InducedSetOrder
import Definitions.hex_fb.hex_70.Def_SurelyBetter_CLB_Model
import Definitions.hex_57.hex_9b.Def_SurelyBetter_CLB_Supplement_Smooth

open SurelyBetter
open SurelyBetter.CLB
open SurelyBetter.CLB.Supplement

open SurelyBetter.CLB MeasureTheory
theorem solution {S : Type*} [Fintype S] (φ : ℝ → ℝ)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_C2 : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hφ'_pos : ∀ a : ℝ, 0 < a → 0 < deriv φ a)
    (hφ''_nonpos : ∀ a : ℝ, 0 < a → deriv (deriv φ) a ≤ 0)
    (hlog : ∀ a : ℝ, 0 < a → -deriv (deriv φ) a / deriv φ a ≤ 1 / a)
    (μ : Measure (stdSimplex ℝ S)) [IsProbabilityMeasure μ] :
    MOMOn (smoothV φ μ) (Profiles (Set.Ici 0)) := by
      have hopen : IsOpen (Set.Ioi (0:ℝ)) := isOpen_Ioi
      have hC2' : ContDiffOn ℝ (1 + 1) φ (Set.Ioi 0) := hφ_C2.of_le (by norm_num)
      obtain ⟨hdiff1, -, hC1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hopen).1 hC2'
      have hdiff2 : DifferentiableOn ℝ (deriv φ) (Set.Ioi 0) := hC1.differentiableOn one_ne_zero
      have hd1 : ∀ a : ℝ, 0 < a → DifferentiableAt ℝ φ a := fun a ha =>
        hdiff1.differentiableAt (hopen.mem_nhds ha)
      have hd2 : ∀ a : ℝ, 0 < a → DifferentiableAt ℝ (deriv φ) a := fun a ha =>
        hdiff2.differentiableAt (hopen.mem_nhds ha)
      -- m_y monotone
      have hm : ∀ y : ℝ, 0 ≤ y → MonotoneOn (fun a => (a - y) * deriv φ a) (Set.Ioi 0) := by
        intro y hy
        apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        · intro a ha
          exact ((continuousAt_id.sub continuousAt_const).mul
            (hd2 a ha).continuousAt).continuousWithinAt
        · rw [interior_Ioi]
          intro a ha
          exact ((differentiableAt_id.sub (differentiableAt_const _)).mul (hd2 a ha)).differentiableWithinAt
        · rw [interior_Ioi]
          intro a ha
          have ha' : (0:ℝ) < a := ha
          have hder : HasDerivAt (fun a => (a - y) * deriv φ a)
              (1 * deriv φ a + (a - y) * deriv (deriv φ) a) a :=
            ((hasDerivAt_id a).sub_const y).mul (hd2 a ha').hasDerivAt
          rw [hder.deriv]
          have h1 := hφ'_pos a ha'
          have h2 := hφ''_nonpos a ha'
          have h3 := hlog a ha'
          rw [div_le_div_iff₀ h1 ha'] at h3
          nlinarith
      have hP : ∀ y x x' β α : ℝ, 0 ≤ y → 0 ≤ x → x ≤ x' → 0 ≤ β → β ≤ α → α ≤ 1 →
          φ (α*x + (1-α)*y) - φ (β*x + (1-β)*y) ≤ φ (α*x' + (1-α)*y) - φ (β*x' + (1-β)*y) := by
        intro y x x' β α hy hx hxx' hβ hβα hα1
        rcases eq_or_lt_of_le hβ with hβ0 | hβpos
        · subst hβ0
          have h1 : φ (α*x + (1-α)*y) ≤ φ (α*x' + (1-α)*y) := by
            apply hφ_mono.monotoneOn
            · show (0:ℝ) ≤ _
              have : 0 ≤ 1 - α := by linarith
              positivity
            · show (0:ℝ) ≤ _
              have : 0 ≤ 1 - α := by linarith
              have : 0 ≤ x' := by linarith
              positivity
            · have : α * x ≤ α * x' := mul_le_mul_of_nonneg_left hxx' hβα
              linarith
          simp only [zero_mul, sub_zero, one_mul, zero_add]
          linarith
        · have hαpos : 0 < α := lt_of_lt_of_le hβpos hβα
          have h1α : 0 ≤ 1 - α := by linarith
          have h1β : 0 ≤ 1 - β := by linarith
          have hD : MonotoneOn (fun z => φ (α*z + (1-α)*y) - φ (β*z + (1-β)*y)) (Set.Ici 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
            · apply ContinuousOn.sub
              · refine hφ_cont.comp (by fun_prop) ?_
                intro z hz
                have hz' : (0:ℝ) ≤ z := hz
                show (0:ℝ) ≤ _
                positivity
              · refine hφ_cont.comp (by fun_prop) ?_
                intro z hz
                have hz' : (0:ℝ) ≤ z := hz
                show (0:ℝ) ≤ _
                positivity
            · rw [interior_Ici]
              intro z hz
              have hz' : (0:ℝ) < z := hz
              have hwα : 0 < α*z + (1-α)*y := by positivity
              have hwβ : 0 < β*z + (1-β)*y := by positivity
              apply DifferentiableAt.differentiableWithinAt
              apply DifferentiableAt.sub
              · exact (hd1 _ hwα).comp z (by fun_prop)
              · exact (hd1 _ hwβ).comp z (by fun_prop)
            · rw [interior_Ici]
              intro z hz
              have hz' : (0:ℝ) < z := hz
              have hwα : 0 < α*z + (1-α)*y := by positivity
              have hwβ : 0 < β*z + (1-β)*y := by positivity
              have hα' : HasDerivAt (fun z => α*z + (1-α)*y) (α*1) z :=
                ((hasDerivAt_id z).const_mul α).add_const _
              have hβ' : HasDerivAt (fun z => β*z + (1-β)*y) (β*1) z :=
                ((hasDerivAt_id z).const_mul β).add_const _
              have hder : HasDerivAt (fun z => φ (α*z + (1-α)*y) - φ (β*z + (1-β)*y))
                  (deriv φ (α*z + (1-α)*y) * (α*1) - deriv φ (β*z + (1-β)*y) * (β*1)) z :=
                ((hd1 _ hwα).hasDerivAt.comp z hα').sub ((hd1 _ hwβ).hasDerivAt.comp z hβ')
              rw [hder.deriv]
              set A := deriv φ (α*z + (1-α)*y) with hA
              set B := deriv φ (β*z + (1-β)*y) with hB
              have hApos : 0 < A := hφ'_pos _ hwα
              have hBpos : 0 < B := hφ'_pos _ hwβ
              rcases lt_trichotomy y z with hyz | hyz | hyz
              · have hle : β*z + (1-β)*y ≤ α*z + (1-α)*y := by nlinarith
                have := hm y hy hwβ hwα hle
                simp only at this
                rw [← hA, ← hB] at this
                have key : 0 ≤ (z - y) * (α * A - β * B) := by nlinarith
                have := (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < z - y)).1 key
                nlinarith
              · subst hyz
                have hAB : A = B := by
                  rw [hA, hB]; congr 1; ring
                rw [hAB]
                nlinarith
              · have hle : α*z + (1-α)*y ≤ β*z + (1-β)*y := by nlinarith
                have := hm y hy hwα hwβ hle
                simp only at this
                rw [← hA, ← hB] at this
                have key : 0 ≤ (y - z) * (α * A - β * B) := by nlinarith
                have := (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < y - z)).1 key
                nlinarith
          have := hD (show (0:ℝ) ≤ x from hx) (show (0:ℝ) ≤ x' by linarith) hxx'
          simp only at this
          linarith
      have hint : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) →
          Integrable (fun p : stdSimplex ℝ S => φ (∑ s, v s * (p : S → ℝ) s)) μ := by
        intro v hv
        have hc : Continuous (fun p : stdSimplex ℝ S => φ (∑ s, v s * (p : S → ℝ) s)) := by
          refine hφ_cont.comp_continuous (continuous_finsetSum _ (fun s _ =>
            continuous_const.mul ((continuous_apply s).comp continuous_subtype_val))) (fun p => ?_)
          exact Finset.sum_nonneg (fun s _ => mul_nonneg (hv s) (p.2.1 s))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmixeq : ∀ (t : ℝ) (f g : S → ℝ) (p : stdSimplex ℝ S), ∑ s, mix t f g s * (p : S → ℝ) s
          = t * ∑ s, f s * (p:S→ℝ) s + (1-t) * ∑ s, g s * (p:S→ℝ) s := by
        intro t f g p
        simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun s _ => by ring)
      have hmixnn : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ f g : S → ℝ, (∀ s, 0 ≤ f s) → (∀ s, 0 ≤ g s) →
          ∀ s, 0 ≤ mix t f g s := by
        intro t ht f g hf hg s
        simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := ht.1
        have : 0 ≤ 1 - t := by linarith [ht.2]
        have := hf s
        have := hg s
        positivity
      have hkey : ∀ f f' g : S → ℝ, (∀ s, 0 ≤ f s) → (∀ s, 0 ≤ f' s) → (∀ s, 0 ≤ g s) →
          (∀ s, f s ≤ f' s) → ∀ β α : ℝ, 0 ≤ β → β ≤ α → α ≤ 1 →
          smoothV φ μ (mix α f g) - smoothV φ μ (mix β f g)
            ≤ smoothV φ μ (mix α f' g) - smoothV φ μ (mix β f' g) := by
        intro f f' g hf hf' hg hff' β α hβ hβα hα1
        have hαI : α ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hα1⟩
        have hβI : β ∈ Set.Icc (0:ℝ) 1 := ⟨hβ, by linarith⟩
        have I1 := hint _ (hmixnn α hαI f g hf hg)
        have I2 := hint _ (hmixnn β hβI f g hf hg)
        have I3 := hint _ (hmixnn α hαI f' g hf' hg)
        have I4 := hint _ (hmixnn β hβI f' g hf' hg)
        unfold smoothV
        rw [← integral_sub I1 I2, ← integral_sub I3 I4]
        apply integral_mono (I1.sub I2) (I3.sub I4)
        intro p
        simp only [Pi.sub_apply, hmixeq]
        have hp : ∀ s, 0 ≤ (p : S → ℝ) s := p.2.1
        apply hP
        · exact Finset.sum_nonneg (fun s _ => mul_nonneg (hg s) (hp s))
        · exact Finset.sum_nonneg (fun s _ => mul_nonneg (hf s) (hp s))
        · exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_right (hff' s) (hp s))
        · exact hβ
        · exact hβα
        · exact hα1
      intro f hf f' hf' g hg hle
      intro a ha b hb
      rcases le_total a b with hab | hab
      · rw [inf_of_le_left hab, sup_of_le_right hab]
        exact ⟨ha, hb⟩
      · rw [inf_of_le_right hab, sup_of_le_left hab]
        have hk := hkey f f' g hf hf' hg hle b a hb.1.1 hab ha.1.2
        have h1 := ha.2 b hb.1
        have h2 := hb.2 a ha.1
        exact ⟨⟨hb.1, fun γ hγ => (ha.2 γ hγ).trans (by linarith)⟩,
          ⟨ha.1, fun γ hγ => (hb.2 γ hγ).trans (by linarith)⟩⟩
