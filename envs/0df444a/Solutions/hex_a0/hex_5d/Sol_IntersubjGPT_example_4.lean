-- Prove2me | solution 1 for IntersubjGPT.example_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:23:00.494662+00:00
-- url     : https://prove2.me/submissions/c85b1bbb-5141-422b-a29b-f543e79981e1

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_30.hex_6b.Def_IntersubjGPT_Examples

open IntersubjGPT

/-- The eight vertices of the state space of Example 4. -/
private noncomputable def ex4V : Fin 8 → Fin 5 → ℝ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![1 / 2, 1 / 2, 0, 0, 1 / 2], ![1 / 2, 0, 1 / 2, 0, 1 / 2], ![0, 1 / 2, 0, 1 / 2, 1 / 2],
    ![0, 0, 1 / 2, 1 / 2, 1 / 2]]

private lemma ex4V_mem (k : Fin 8) : ex4V k ∈ ex4State := by
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> fin_cases k <;> (try fin_cases i) <;>
    simp [ex4V] <;> norm_num

private lemma ex4_convex : Convex ℝ ex4State := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have := hx0 i; have := hy0 i; positivity
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  · linear_combination a * hx3 + b * hy3 + hab

private lemma ex4_hull (x : Fin 5 → ℝ) (hx : x ∈ ex4State) :
    x ∈ convexHull ℝ (Set.range ex4V) := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hmem : ∀ k, ex4V k ∈ convexHull ℝ (Set.range ex4V) :=
    fun k => subset_convexHull ℝ _ (Set.mem_range_self k)
  by_cases h4 : x 4 = 0
  · let w : Fin 8 → ℝ := ![x 0, x 1, x 2, x 3, 0, 0, 0, 0]
    have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := by
      intro k _; fin_cases k <;> simp [w, h0]
    have hw1 : ∑ k, w k = 1 := by
      simp [w, Fin.sum_univ_eight]; linarith
    have := (convex_convexHull ℝ (Set.range ex4V)).sum_mem hw0 hw1 (fun k _ => hmem k)
    convert this using 1
    funext i
    fin_cases i <;> simp [w, ex4V, Fin.sum_univ_eight, h4]
  · have hx4 : 0 < x 4 := lt_of_le_of_ne (h0 4) (Ne.symm h4)
    set P := x 0 + x 3 with hP
    set Q := x 1 + x 2 with hQ
    have hPpos : 0 < P := by linarith
    have hQpos : 0 < Q := by linarith
    let w : Fin 8 → ℝ :=
      ![x 0 * (1 - x 4 / P), x 1 * (1 - x 4 / Q), x 2 * (1 - x 4 / Q), x 3 * (1 - x 4 / P),
        2 * (x 4 * x 0 * x 1 / (P * Q)), 2 * (x 4 * x 0 * x 2 / (P * Q)),
        2 * (x 4 * x 3 * x 1 / (P * Q)), 2 * (x 4 * x 3 * x 2 / (P * Q))]
    have hfP : 0 ≤ 1 - x 4 / P := by
      rw [sub_nonneg, div_le_one hPpos]; exact h1
    have hfQ : 0 ≤ 1 - x 4 / Q := by
      rw [sub_nonneg, div_le_one hQpos]; exact h2
    have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := by
      intro k _
      have := h0 0; have := h0 1; have := h0 2; have := h0 3
      fin_cases k <;> simp only [w] <;> simp <;> positivity
    have hPQ : P * Q ≠ 0 := by positivity
    have key : x 4 * x 0 * x 1 / (P * Q) + x 4 * x 0 * x 2 / (P * Q) +
        x 4 * x 3 * x 1 / (P * Q) + x 4 * x 3 * x 2 / (P * Q) = x 4 := by
      rw [← add_div, ← add_div, ← add_div, div_eq_iff hPQ, hP, hQ]
      ring
    have keyP : x 0 * (1 - x 4 / P) + x 3 * (1 - x 4 / P) = P - x 4 := by
      rw [← add_mul, ← hP]; field_simp
    have keyQ : x 1 * (1 - x 4 / Q) + x 2 * (1 - x 4 / Q) = Q - x 4 := by
      rw [← add_mul, ← hQ]; field_simp
    have hw1 : ∑ k, w k = 1 := by
      have e : ∑ k, w k = x 0 * (1 - x 4 / P) + x 1 * (1 - x 4 / Q) + x 2 * (1 - x 4 / Q) +
          x 3 * (1 - x 4 / P) + 2 * (x 4 * x 0 * x 1 / (P * Q)) + 2 * (x 4 * x 0 * x 2 / (P * Q)) +
          2 * (x 4 * x 3 * x 1 / (P * Q)) + 2 * (x 4 * x 3 * x 2 / (P * Q)) := by
        rw [Fin.sum_univ_eight]; rfl
      rw [e]
      linarith
    have := (convex_convexHull ℝ (Set.range ex4V)).sum_mem hw0 hw1 (fun k _ => hmem k)
    convert this using 1
    funext i
    fin_cases i <;> simp [w, ex4V, Fin.sum_univ_eight] <;> field_simp <;> ring

private lemma ex4_affine_formula (f : ex4State → ℝ) (c : Fin 5 → ℝ) (d : ℝ)
    (hf : ∀ s : ex4State, f s = ∑ j, c j * (s : Fin 5 → ℝ) j + d) : IsAffineOn ex4State f := by
  intro s t r θ _ _ hr
  rw [hf, hf, hf, hr]
  simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma ex4_sub_affine {f g : ex4State → ℝ} (hf : IsAffineOn ex4State f)
    (hg : IsAffineOn ex4State g) : IsAffineOn ex4State (fun s => f s - g s) := by
  intro s t r θ h0 h1 hr
  simp only
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]
  ring

/-- An affine function on the state space which is nonnegative at the eight vertices is
nonnegative. -/
private lemma ex4_nonneg (f : ex4State → ℝ) (hf : IsAffineOn ex4State f)
    (hv : ∀ k, 0 ≤ f ⟨ex4V k, ex4V_mem k⟩) : ∀ s, 0 ≤ f s := by
  let C : Set (Fin 5 → ℝ) := {e | ∃ h : e ∈ ex4State, 0 ≤ f ⟨e, h⟩}
  have hC : Convex ℝ C := by
    rintro e₁ ⟨h₁, f₁⟩ e₂ ⟨h₂, f₂⟩ a b ha hb hab
    refine ⟨ex4_convex h₁ h₂ ha hb hab, ?_⟩
    have hb' : b = 1 - a := by linarith
    rw [hf ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ⟨a • e₁ + b • e₂, ex4_convex h₁ h₂ ha hb hab⟩ a ha (by linarith)
      (by simp [hb'])]
    have : 0 ≤ 1 - a := by linarith
    positivity
  have hsub : Set.range ex4V ⊆ C := by
    rintro _ ⟨k, rfl⟩
    exact ⟨ex4V_mem k, hv k⟩
  intro s
  obtain ⟨h, hs⟩ := convexHull_min hsub hC (ex4_hull s s.2)
  exact hs

private noncomputable def vx (k : Fin 8) : ex4State := ⟨ex4V k, ex4V_mem k⟩

/-- Every affine function on the state space of Example 4 is given by a linear formula. -/
private lemma ex4_repr (f : ex4State → ℝ) (hf : IsAffineOn ex4State f) (s : ex4State) :
    f s = f (vx 0) * (s : Fin 5 → ℝ) 0 + f (vx 1) * (s : Fin 5 → ℝ) 1 +
      f (vx 2) * (s : Fin 5 → ℝ) 2 + f (vx 3) * (s : Fin 5 → ℝ) 3 +
      (2 * f (vx 4) - f (vx 0) - f (vx 1)) * (s : Fin 5 → ℝ) 4 := by
  set g : ex4State → ℝ := fun s => f (vx 0) * (s : Fin 5 → ℝ) 0 + f (vx 1) * (s : Fin 5 → ℝ) 1 +
      f (vx 2) * (s : Fin 5 → ℝ) 2 + f (vx 3) * (s : Fin 5 → ℝ) 3 +
      (2 * f (vx 4) - f (vx 0) - f (vx 1)) * (s : Fin 5 → ℝ) 4 with hgdef
  have hg : IsAffineOn ex4State g := by
    refine ex4_affine_formula g ![f (vx 0), f (vx 1), f (vx 2), f (vx 3),
      2 * f (vx 4) - f (vx 0) - f (vx 1)] 0 fun s => ?_
    simp [g, Fin.sum_univ_five]
  have hp1 : (![1 / 3, 1 / 3, 1 / 3, 0, 1 / 3] : Fin 5 → ℝ) ∈ ex4State := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> (try fin_cases i) <;> simp <;> norm_num
  have hp2 : (![1 / 3, 1 / 3, 0, 1 / 3, 1 / 3] : Fin 5 → ℝ) ∈ ex4State := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> (try fin_cases i) <;> simp <;> norm_num
  have hp3 : (![1 / 3, 0, 1 / 3, 1 / 3, 1 / 3] : Fin 5 → ℝ) ∈ ex4State := by
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩ <;> (try fin_cases i) <;> simp <;> norm_num
  have r5 : f (vx 5) = f (vx 4) + f (vx 2) / 2 - f (vx 1) / 2 := by
    have h1 := hf (vx 5) (vx 1) ⟨_, hp1⟩ (2 / 3) (by norm_num) (by norm_num) (by
      funext i; fin_cases i <;> simp [vx, ex4V] <;> norm_num)
    have h2 := hf (vx 4) (vx 2) ⟨_, hp1⟩ (2 / 3) (by norm_num) (by norm_num) (by
      funext i; fin_cases i <;> simp [vx, ex4V] <;> norm_num)
    linarith
  have r6 : f (vx 6) = f (vx 4) + f (vx 3) / 2 - f (vx 0) / 2 := by
    have h1 := hf (vx 6) (vx 0) ⟨_, hp2⟩ (2 / 3) (by norm_num) (by norm_num) (by
      funext i; fin_cases i <;> simp [vx, ex4V] <;> norm_num)
    have h2 := hf (vx 4) (vx 3) ⟨_, hp2⟩ (2 / 3) (by norm_num) (by norm_num) (by
      funext i; fin_cases i <;> simp [vx, ex4V] <;> norm_num)
    linarith
  have r7 : f (vx 7) = f (vx 5) + f (vx 3) / 2 - f (vx 0) / 2 := by
    have h1 := hf (vx 7) (vx 0) ⟨_, hp3⟩ (2 / 3) (by norm_num) (by norm_num) (by
      funext i; fin_cases i <;> simp [vx, ex4V] <;> norm_num)
    have h2 := hf (vx 5) (vx 3) ⟨_, hp3⟩ (2 / 3) (by norm_num) (by norm_num) (by
      funext i; fin_cases i <;> simp [vx, ex4V] <;> norm_num)
    linarith
  have hvert : ∀ k, f (vx k) = g (vx k) := by
    intro k
    fin_cases k <;> simp [g, vx, ex4V] at r5 r6 r7 ⊢ <;> linarith
  have h1 := ex4_nonneg (fun s => f s - g s) (ex4_sub_affine hf hg)
    (fun k => by have := hvert k; simp only [vx] at this; simp [this]) s
  have h2 := ex4_nonneg (fun s => g s - f s) (ex4_sub_affine hg hf)
    (fun k => by have := hvert k; simp only [vx] at this; simp [this]) s
  show f s = g s
  linarith

/-- An affine function vanishing at `e₁, …, e₄` and at one of the other four vertices
vanishes. -/
private lemma ex4_vanish (f : ex4State → ℝ) (hf : IsAffineOn ex4State f)
    (h0 : f (vx 0) = 0) (h1 : f (vx 1) = 0) (h2 : f (vx 2) = 0) (h3 : f (vx 3) = 0)
    (k : Fin 8) (hk : 4 ≤ k.val) (hfk : f (vx k) = 0) : ∀ s, f s = 0 := by
  have h4 : ((vx k : ex4State) : Fin 5 → ℝ) 4 = 1 / 2 := by
    fin_cases k <;> simp [vx, ex4V] at hk ⊢
  have hr := ex4_repr f hf
  have hκ : f (vx 4) = 0 := by
    have := hr (vx k)
    rw [h0, h1, h2, h3, hfk, h4] at this
    linarith
  intro s
  rw [hr s, h0, h1, h2, h3, hκ]
  ring

private lemma ex4A_eff (i : Fin 4) : ex4A i ∈ effects ex4State := by
  refine ⟨?_, fun s => s.2.1 _, fun s => ?_⟩
  · intro s t r θ _ _ hr
    simp only [ex4A]
    rw [hr]
    simp
  · obtain ⟨h0, _, _, h3⟩ := s.2
    show ex4A i s ≤ 1
    have := h0 0; have := h0 1; have := h0 2; have := h0 3
    fin_cases i <;> simp only [ex4A] <;> simp <;> linarith

private lemma ex4A_sum (s : ex4State) :
    ex4A 0 s + ex4A 1 s + ex4A 2 s + ex4A 3 s = 1 := s.2.2.2.2

private lemma ex4A_meas : ex4A ∈ Meas (effects ex4State) 1 (Fin 4) := by
  refine ⟨ex4A_eff, ?_⟩
  funext s
  simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.one_apply]
  exact ex4A_sum s

private lemma ex4_eff_add {f g : ex4State → ℝ} (hf : IsAffineOn ex4State f)
    (hg : IsAffineOn ex4State g) : IsAffineOn ex4State (f + g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.add_apply]
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]
  ring

/-- Two-outcome measurements without a nonzero common lower bound are completely
intersubjective (as in Example 3). -/
private lemma ex4_cis_two (M : Fin 2 → ex4State → ℝ)
    (hsharp : ∀ e ∈ effects ex4State, e ≤ M 0 → e ≤ M 1 → ∀ s, e s = 0) :
    IsCompletelyIntersubjective (effects ex4State) 1 M := by
  intro Y _ _ B hB hcg C hC
  obtain ⟨π, hπ⟩ := hcg
  obtain ⟨hCmeas, hC1, hC2⟩ := hC
  have hBy : ∀ y, B y = (if π 0 = y then M 0 else 0) + (if π 1 = y then M 1 else 0) := by
    intro y
    rw [← hπ y, Finset.sum_filter, Fin.sum_univ_two]
  have hCnn : ∀ q, 0 ≤ C q := fun q => (hCmeas.1 q).2.1
  have hoff : ∀ y y', y ≠ y' → C (y, y') = 0 := by
    intro y y' hyy'
    have he : C (y, y') ∈ effects ex4State := hCmeas.1 (y, y')
    have hle1 : C (y, y') ≤ B y := by
      rw [← hC1 y]
      exact Finset.single_le_sum (f := fun y'' => C (y, y'')) (fun i _ => hCnn (y, i))
        (Finset.mem_univ y')
    have hle2 : C (y, y') ≤ B y' := by
      rw [← hC2 y']
      exact Finset.single_le_sum (f := fun y'' => C (y'', y')) (fun i _ => hCnn (i, y'))
        (Finset.mem_univ y)
    rw [hBy] at hle1 hle2
    by_cases hc1 : π 0 = y ∧ π 1 = y'
    · obtain ⟨ha, hb⟩ := hc1
      have hb' : π 1 ≠ y := by rw [hb]; exact Ne.symm hyy'
      have ha' : π 0 ≠ y' := by rw [ha]; exact hyy'
      rw [if_pos ha, if_neg hb', add_zero] at hle1
      rw [if_neg ha', if_pos hb, zero_add] at hle2
      funext s
      exact hsharp _ he hle1 hle2 s
    by_cases hc2 : π 0 = y' ∧ π 1 = y
    · obtain ⟨ha, hb⟩ := hc2
      have hb' : π 1 ≠ y' := by rw [hb]; exact hyy'
      have ha' : π 0 ≠ y := by rw [ha]; exact Ne.symm hyy'
      rw [if_neg ha', if_pos hb, zero_add] at hle1
      rw [if_pos ha, if_neg hb', add_zero] at hle2
      funext s
      exact hsharp _ he hle2 hle1 s
    funext s
    have h1 := hle1 s
    have h2 := hle2 s
    have h0 := hCnn (y, y') s
    simp only [Pi.add_apply, ite_apply, Pi.zero_apply] at h1 h2 h0
    show C (y, y') s = 0
    refine le_antisymm ?_ h0
    by_cases p0y : π 0 = y
    · have p0y' : π 0 ≠ y' := by rw [p0y]; exact hyy'
      by_cases p1y' : π 1 = y'
      · exact absurd ⟨p0y, p1y'⟩ hc1
      · rw [if_neg p0y', if_neg p1y'] at h2
        linarith
    · by_cases p1y : π 1 = y
      · have p1y' : π 1 ≠ y' := by rw [p1y]; exact hyy'
        by_cases p0y' : π 0 = y'
        · exact absurd ⟨p0y', p1y⟩ hc2
        · rw [if_neg p0y', if_neg p1y'] at h2
          linarith
      · rw [if_neg p0y, if_neg p1y] at h1
        linarith
  have hdiag : ∑ y, C (y, y) = ∑ y, B y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hC1 y, Finset.sum_eq_single y (fun y' _ hy' => hoff y y' (Ne.symm hy'))
      (fun h => absurd (Finset.mem_univ y) h)]
  rw [hdiag, hB.2, one_smul]

private lemma ex4_zero_of_le {b g : ex4State → ℝ} (hb : b ∈ effects ex4State) (hle : b ≤ g)
    (v : ex4State) (hg : g v = 0) : b v = 0 :=
  le_antisymm (hg ▸ hle v) (hb.2.1 v)

private lemma ex4_vx_val (k : Fin 8) (j : Fin 5) : ((vx k : ex4State) : Fin 5 → ℝ) j = ex4V k j :=
  rfl

theorem solution :
    ex4A ∈ Meas (effects ex4State) 1 (Fin 4) ∧
      IsElementwiseSharp (effects ex4State) 1 ex4A ∧
      ex4A ∈ Set.extremePoints ℝ (Meas (effects ex4State) 1 (Fin 4)) ∧
      ¬ IsCompletelyIntersubjective (effects ex4State) 1 ex4A ∧
      ex4AJoint ∈ JM (effects ex4State) 1 ex4B ex4C ∧
      IsCompletelyIntersubjective (effects ex4State) 1 ex4B ∧
      IsCompletelyIntersubjective (effects ex4State) 1 ex4C ∧
      (∀ i, ex4StateVec i ∈ ex4State) ∧
      (∀ (i : Fin 4) (h : ex4StateVec i ∈ ex4State), ex4A i ⟨ex4StateVec i, h⟩ = 1) ∧
      (∀ A' ∈ Meas (effects ex4State) 1 (Fin 4),
        (∀ (i : Fin 4) (h : ex4StateVec i ∈ ex4State), A' i ⟨ex4StateVec i, h⟩ = 1) →
          A' = ex4A) := by
  -- values of the coordinate effects at the vertices
  have hAv : ∀ (i : Fin 4) (k : Fin 8), ex4A i (vx k) = ex4V k (Fin.castSucc i) :=
    fun _ _ => rfl
  have hSV : ∀ i, ex4StateVec i ∈ ex4State := by
    intro i
    refine ⟨fun j => ?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;>
      simp [ex4StateVec]
  have hSVeq : ∀ (i : Fin 4) (h : ex4StateVec i ∈ ex4State),
      (⟨ex4StateVec i, h⟩ : ex4State) = vx (Fin.castLE (by norm_num) i) := by
    intro i h
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp [ex4StateVec, vx, ex4V]
  refine ⟨ex4A_meas, ?_, ?_, ?_, ?_, ?_, ?_, hSV, ?_, ?_⟩
  · -- elementwise sharp
    intro i x x' hxx' b hb hbx hbx'
    have key : b ≤ ex4A i ∧ b ≤ 1 - ex4A i := by
      fin_cases x <;> fin_cases x'
      · exact absurd rfl hxx'
      · exact ⟨hbx, hbx'⟩
      · exact ⟨hbx', hbx⟩
      · exact absurd rfl hxx'
    obtain ⟨h1, h2⟩ := key
    have hz : ∀ s, b s = 0 := by
      fin_cases i
      · refine ex4_vanish b hb.1 ?_ ?_ ?_ ?_ 6 (by decide) ?_
        · exact ex4_zero_of_le hb h2 _ (by simp [hAv, ex4V])
        all_goals exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
      · refine ex4_vanish b hb.1 ?_ ?_ ?_ ?_ 5 (by decide) ?_
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h2 _ (by simp [hAv, ex4V])
        all_goals exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
      · refine ex4_vanish b hb.1 ?_ ?_ ?_ ?_ 4 (by decide) ?_
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h2 _ (by simp [hAv, ex4V])
        all_goals exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
      · refine ex4_vanish b hb.1 ?_ ?_ ?_ ?_ 4 (by decide) ?_
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h2 _ (by simp [hAv, ex4V])
        · exact ex4_zero_of_le hb h1 _ (by simp [hAv, ex4V])
    intro s
    simp [hz s]
  · -- extreme point
    refine ⟨ex4A_meas, ?_⟩
    intro B hB C hC hseg
    obtain ⟨a, c, ha, hc, hac, hA⟩ := hseg
    have hBz : ∀ i v, ex4A i v = 0 → B i v = 0 := by
      intro i v hv
      have h := congrFun (congrFun hA i) v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      have h1 := (hB.1 i).2.1 v
      have h2 := (hC.1 i).2.1 v
      simp only [Pi.zero_apply] at h1 h2
      rw [hv] at h
      nlinarith
    have hBsum : ∀ v, B 0 v + B 1 v + B 2 v + B 3 v = 1 := by
      intro v
      have := congrFun hB.2 v
      simpa [Fin.sum_univ_four] using this
    have hBnn : ∀ i v, 0 ≤ B i v := fun i v => (hB.1 i).2.1 v
    -- vanishing at the vertices
    have z : ∀ (i : Fin 4) (k : Fin 8), ex4V k (Fin.castSucc i) = 0 → B i (vx k) = 0 :=
      fun i k h => hBz i (vx k) h
    have b00 : B 0 (vx 0) = 1 := by
      have := hBsum (vx 0)
      rw [z 1 0 (by simp [ex4V]), z 2 0 (by simp [ex4V]), z 3 0 (by simp [ex4V])] at this
      linarith
    have b11 : B 1 (vx 1) = 1 := by
      have := hBsum (vx 1)
      rw [z 0 1 (by simp [ex4V]), z 2 1 (by simp [ex4V]), z 3 1 (by simp [ex4V])] at this
      linarith
    have b22 : B 2 (vx 2) = 1 := by
      have := hBsum (vx 2)
      rw [z 0 2 (by simp [ex4V]), z 1 2 (by simp [ex4V]), z 3 2 (by simp [ex4V])] at this
      linarith
    have b33 : B 3 (vx 3) = 1 := by
      have := hBsum (vx 3)
      rw [z 0 3 (by simp [ex4V]), z 1 3 (by simp [ex4V]), z 2 3 (by simp [ex4V])] at this
      linarith
    have hdiff : ∀ (i : Fin 4) (k : Fin 8), 4 ≤ k.val → ex4V k (Fin.castSucc i) = 0 →
        B i (vx 0) = ex4A i (vx 0) → B i (vx 1) = ex4A i (vx 1) →
        B i (vx 2) = ex4A i (vx 2) → B i (vx 3) = ex4A i (vx 3) → B i = ex4A i := by
      intro i k hk hk0 e0 e1 e2 e3
      have h := ex4_vanish (fun s => B i s - ex4A i s)
        (ex4_sub_affine (hB.1 i).1 (ex4A_eff i).1)
        (by show B i (vx 0) - ex4A i (vx 0) = 0; rw [e0]; ring)
        (by show B i (vx 1) - ex4A i (vx 1) = 0; rw [e1]; ring)
        (by show B i (vx 2) - ex4A i (vx 2) = 0; rw [e2]; ring)
        (by show B i (vx 3) - ex4A i (vx 3) = 0; rw [e3]; ring)
        k hk (by show B i (vx k) - ex4A i (vx k) = 0; rw [z i k hk0, hAv, hk0]; ring)
      funext s
      have := h s
      linarith
    have q : ∀ (i : Fin 4) (k : Fin 8), ex4V k (Fin.castSucc i) = 0 →
        B i (vx k) = ex4A i (vx k) := by
      intro i k h
      rw [z i k h, hAv, h]
    have hB0 : B 0 = ex4A 0 := hdiff 0 6 (by decide) (by simp [ex4V])
      (by rw [b00, hAv]; simp [ex4V]) (q 0 1 (by simp [ex4V])) (q 0 2 (by simp [ex4V]))
      (q 0 3 (by simp [ex4V]))
    have hB1 : B 1 = ex4A 1 := hdiff 1 5 (by decide) (by simp [ex4V])
      (q 1 0 (by simp [ex4V])) (by rw [b11, hAv]; simp [ex4V]) (q 1 2 (by simp [ex4V]))
      (q 1 3 (by simp [ex4V]))
    have hB2 : B 2 = ex4A 2 := hdiff 2 4 (by decide) (by simp [ex4V])
      (q 2 0 (by simp [ex4V])) (q 2 1 (by simp [ex4V])) (by rw [b22, hAv]; simp [ex4V])
      (q 2 3 (by simp [ex4V]))
    have hB3 : B 3 = ex4A 3 := hdiff 3 4 (by decide) (by simp [ex4V])
      (q 3 0 (by simp [ex4V])) (q 3 1 (by simp [ex4V])) (q 3 2 (by simp [ex4V]))
      (by rw [b33, hAv]; simp [ex4V])
    funext i
    fin_cases i
    · exact hB0
    · exact hB1
    · exact hB2
    · exact hB3
  · -- not completely intersubjective: the coarse-graining `(a₁ + a₄, a₂ + a₃)`
    intro hCIS
    let E : Fin 2 → ex4State → ℝ := ![ex4A 0 + ex4A 3, ex4A 1 + ex4A 2]
    let x4 : ex4State → ℝ := fun s => (s : Fin 5 → ℝ) 4
    have hE0 : ∀ s, E 0 s = (s : Fin 5 → ℝ) 0 + (s : Fin 5 → ℝ) 3 := fun s => rfl
    have hE1 : ∀ s, E 1 s = (s : Fin 5 → ℝ) 1 + (s : Fin 5 → ℝ) 2 := fun s => rfl
    have hEsum : ∀ s, E 0 s + E 1 s = 1 := by
      intro s; rw [hE0, hE1]; have := ex4A_sum s; simp only [ex4A] at this; simp at this ⊢
      linarith
    have hEeff : ∀ y, E y ∈ effects ex4State := by
      intro y
      fin_cases y
      · refine ⟨ex4_eff_add (ex4A_eff 0).1 (ex4A_eff 3).1, fun s => ?_, fun s => ?_⟩
        · have := (ex4A_eff 0).2.1 s; have := (ex4A_eff 3).2.1 s
          simp only [Pi.zero_apply] at *; show 0 ≤ E 0 s; rw [hE0]
          have h0 := s.2.1 0; have h3 := s.2.1 3; linarith
        · show E 0 s ≤ 1
          have := hEsum s; have := s.2.1 1; have := s.2.1 2; rw [hE1] at *; linarith
      · refine ⟨ex4_eff_add (ex4A_eff 1).1 (ex4A_eff 2).1, fun s => ?_, fun s => ?_⟩
        · show 0 ≤ E 1 s; rw [hE1]; have h1 := s.2.1 1; have h2 := s.2.1 2; linarith
        · show E 1 s ≤ 1
          have := hEsum s; have := s.2.1 0; have := s.2.1 3; rw [hE0] at *; linarith
    have hEmeas : E ∈ Meas (effects ex4State) 1 (Fin 2) := by
      refine ⟨hEeff, ?_⟩
      funext s
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.one_apply]
      exact hEsum s
    have hcg : IsCoarseGraining ex4A E := by
      refine ⟨![0, 1, 1, 0], fun y => ?_⟩
      rw [Finset.sum_filter, Fin.sum_univ_four]
      fin_cases y
      · simp [E]; try abel
      · simp [E]
    have hIS := hCIS (Fin 2) E hEmeas hcg
    have hx4aff : IsAffineOn ex4State x4 := by
      refine ex4_affine_formula x4 ![0, 0, 0, 0, 1] 0 fun s => ?_
      simp [x4, Fin.sum_univ_five]
    let D : Fin 2 × Fin 2 → ex4State → ℝ := fun q =>
      if q.1 = q.2 then (if q.1 = 0 then E 0 - x4 else E 1 - x4) else x4
    have hsubE : ∀ y, IsAffineOn ex4State (E y - x4) := by
      intro y
      have := ex4_sub_affine (hEeff y).1 hx4aff
      exact this
    have hx4le0 : ∀ s, x4 s ≤ E 0 s := fun s => by rw [hE0]; exact s.2.2.1
    have hx4le1 : ∀ s, x4 s ≤ E 1 s := fun s => by rw [hE1]; exact s.2.2.2.1
    have hx4nn : ∀ s, 0 ≤ x4 s := fun s => s.2.1 4
    have hE0nn : ∀ s, 0 ≤ E 0 s := fun s => by rw [hE0]; linarith [s.2.1 0, s.2.1 3]
    have hE1nn : ∀ s, 0 ≤ E 1 s := fun s => by rw [hE1]; linarith [s.2.1 1, s.2.1 2]
    have hD : D ∈ JM (effects ex4State) 1 E E := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rintro ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · refine ⟨hsubE 0, fun s => ?_, fun s => ?_⟩
          · show 0 ≤ E 0 s - x4 s; linarith [hx4le0 s]
          · show E 0 s - x4 s ≤ 1; linarith [hx4nn s, hEsum s, hE1nn s]
        · refine ⟨hx4aff, fun s => hx4nn s, fun s => ?_⟩
          show x4 s ≤ 1; linarith [hx4le0 s, hEsum s, hE1nn s]
        · refine ⟨hx4aff, fun s => hx4nn s, fun s => ?_⟩
          show x4 s ≤ 1; linarith [hx4le0 s, hEsum s, hE1nn s]
        · refine ⟨hsubE 1, fun s => ?_, fun s => ?_⟩
          · show 0 ≤ E 1 s - x4 s; linarith [hx4le1 s]
          · show E 1 s - x4 s ≤ 1; linarith [hx4nn s, hEsum s, hE0nn s]
      · funext s
        simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.one_apply]
        simp only [D]
        simp
        linarith [hEsum s]
      · intro x
        funext s
        fin_cases x <;> simp [D, Fin.sum_univ_two]
      · intro y
        funext s
        fin_cases y <;> simp [D, Fin.sum_univ_two]
    have h := hIS D hD (vx 4)
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply,
      Fin.sum_univ_two] at h
    simp only [D] at h
    simp at h
    rw [hE0, hE1] at h
    simp [x4, vx, ex4V] at h
    norm_num at h
  · -- the joint measurement
    have hJ : ∀ p : Fin 2 × Fin 2, ex4AJoint p = ex4A ⟨2 * p.1.val + p.2.val, by omega⟩ :=
      fun _ => rfl
    refine ⟨⟨fun p => ?_, ?_⟩, ?_, ?_⟩
    · rw [hJ]; exact ex4A_eff _
    · funext s
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.one_apply]
      have := ex4A_sum s
      exact (by
        show ex4A 0 s + ex4A 1 s + (ex4A 2 s + ex4A 3 s) = 1
        linarith)
    · intro x
      funext s
      fin_cases x
      · simp only [Finset.sum_apply, Fin.sum_univ_two]
        show ex4A 0 s + ex4A 1 s = (ex4A 0 + ex4A 1) s
        rfl
      · simp only [Finset.sum_apply, Fin.sum_univ_two]
        show ex4A 2 s + ex4A 3 s = (ex4A 2 + ex4A 3) s
        rfl
    · intro y
      funext s
      fin_cases y
      · simp only [Finset.sum_apply, Fin.sum_univ_two]
        show ex4A 0 s + ex4A 2 s = (ex4A 0 + ex4A 2) s
        rfl
      · simp only [Finset.sum_apply, Fin.sum_univ_two]
        show ex4A 1 s + ex4A 3 s = (ex4A 1 + ex4A 3) s
        rfl
  · -- `B` is completely intersubjective
    refine ex4_cis_two ex4B fun e he h0 h1 => ?_
    have hB0 : ∀ v, ex4B 0 v = ex4A 0 v + ex4A 1 v := fun v => rfl
    have hB1 : ∀ v, ex4B 1 v = ex4A 2 v + ex4A 3 v := fun v => rfl
    refine ex4_vanish e he.1 ?_ ?_ ?_ ?_ 7 (by decide) ?_
    · exact ex4_zero_of_le he h1 _ (by rw [hB1]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h1 _ (by rw [hB1]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h0 _ (by rw [hB0]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h0 _ (by rw [hB0]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h0 _ (by rw [hB0]; simp [hAv, ex4V])
  · -- `C` is completely intersubjective
    refine ex4_cis_two ex4C fun e he h0 h1 => ?_
    have hC0 : ∀ v, ex4C 0 v = ex4A 0 v + ex4A 2 v := fun v => rfl
    have hC1 : ∀ v, ex4C 1 v = ex4A 1 v + ex4A 3 v := fun v => rfl
    refine ex4_vanish e he.1 ?_ ?_ ?_ ?_ 6 (by decide) ?_
    · exact ex4_zero_of_le he h1 _ (by rw [hC1]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h0 _ (by rw [hC0]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h1 _ (by rw [hC1]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h0 _ (by rw [hC0]; simp [hAv, ex4V])
    · exact ex4_zero_of_le he h0 _ (by rw [hC0]; simp [hAv, ex4V])
  · -- `a_i(s_i) = 1`
    intro i h
    fin_cases i <;> simp [ex4A, ex4StateVec]
  · -- uniqueness
    intro A' hA' h1
    have hnn : ∀ i v, 0 ≤ A' i v := fun i v => (hA'.1 i).2.1 v
    have hsum : ∀ v, A' 0 v + A' 1 v + A' 2 v + A' 3 v = 1 := by
      intro v
      have := congrFun hA'.2 v
      simpa [Fin.sum_univ_four] using this
    have v00 : A' 0 (vx 0) = 1 := by have := h1 0 (hSV 0); rwa [hSVeq] at this
    have v11 : A' 1 (vx 1) = 1 := by have := h1 1 (hSV 1); rwa [hSVeq] at this
    have v22 : A' 2 (vx 2) = 1 := by have := h1 2 (hSV 2); rwa [hSVeq] at this
    have v33 : A' 3 (vx 3) = 1 := by have := h1 3 (hSV 3); rwa [hSVeq] at this
    have s0 := hsum (vx 0); have s1 := hsum (vx 1); have s2 := hsum (vx 2)
    have s3 := hsum (vx 3); have s4 := hsum (vx 4)
    have n := fun i v => hnn i v
    have z10 : A' 1 (vx 0) = 0 := by linarith [n 1 (vx 0), n 2 (vx 0), n 3 (vx 0)]
    have z20 : A' 2 (vx 0) = 0 := by linarith [n 1 (vx 0), n 2 (vx 0), n 3 (vx 0)]
    have z30 : A' 3 (vx 0) = 0 := by linarith [n 1 (vx 0), n 2 (vx 0), n 3 (vx 0)]
    have z01 : A' 0 (vx 1) = 0 := by linarith [n 0 (vx 1), n 2 (vx 1), n 3 (vx 1)]
    have z21 : A' 2 (vx 1) = 0 := by linarith [n 0 (vx 1), n 2 (vx 1), n 3 (vx 1)]
    have z31 : A' 3 (vx 1) = 0 := by linarith [n 0 (vx 1), n 2 (vx 1), n 3 (vx 1)]
    have z02 : A' 0 (vx 2) = 0 := by linarith [n 0 (vx 2), n 1 (vx 2), n 3 (vx 2)]
    have z12 : A' 1 (vx 2) = 0 := by linarith [n 0 (vx 2), n 1 (vx 2), n 3 (vx 2)]
    have z32 : A' 3 (vx 2) = 0 := by linarith [n 0 (vx 2), n 1 (vx 2), n 3 (vx 2)]
    have z03 : A' 0 (vx 3) = 0 := by linarith [n 0 (vx 3), n 1 (vx 3), n 2 (vx 3)]
    have z13 : A' 1 (vx 3) = 0 := by linarith [n 0 (vx 3), n 1 (vx 3), n 2 (vx 3)]
    have z23 : A' 2 (vx 3) = 0 := by linarith [n 0 (vx 3), n 1 (vx 3), n 2 (vx 3)]
    -- values at the other vertices via the linear representation
    have r06 := ex4_repr (A' 0) (hA'.1 0).1 (vx 6)
    have r15 := ex4_repr (A' 1) (hA'.1 1).1 (vx 5)
    simp only [ex4_vx_val, ex4V] at r06 r15
    simp at r06 r15
    simp only [v00, z01, z03] at r06
    simp only [z10, v11, z12] at r15
    have p06 := n 0 (vx 6)
    have p15 := n 1 (vx 5)
    have q2 := n 2 (vx 4)
    have q3 := n 3 (vx 4)
    have e04 : A' 0 (vx 4) = 1 / 2 := by linarith only [r06, r15, p06, p15, q2, q3, s4]
    have e14 : A' 1 (vx 4) = 1 / 2 := by linarith only [r06, r15, p06, p15, q2, q3, s4]
    have e24 : A' 2 (vx 4) = 0 := by linarith only [r06, r15, p06, p15, q2, q3, s4]
    have e34 : A' 3 (vx 4) = 0 := by linarith only [r06, r15, p06, p15, q2, q3, s4]
    have hfin : ∀ (i : Fin 4), A' i (vx 0) = ex4A i (vx 0) → A' i (vx 1) = ex4A i (vx 1) →
        A' i (vx 2) = ex4A i (vx 2) → A' i (vx 3) = ex4A i (vx 3) →
        A' i (vx 4) = ex4A i (vx 4) → A' i = ex4A i := by
      intro i e0 e1 e2 e3 e4
      have h := ex4_vanish (fun s => A' i s - ex4A i s)
        (ex4_sub_affine (hA'.1 i).1 (ex4A_eff i).1)
        (by show A' i (vx 0) - ex4A i (vx 0) = 0; rw [e0]; ring)
        (by show A' i (vx 1) - ex4A i (vx 1) = 0; rw [e1]; ring)
        (by show A' i (vx 2) - ex4A i (vx 2) = 0; rw [e2]; ring)
        (by show A' i (vx 3) - ex4A i (vx 3) = 0; rw [e3]; ring)
        4 (by decide) (by show A' i (vx 4) - ex4A i (vx 4) = 0; rw [e4]; ring)
      funext s
      have := h s
      linarith
    have f0 := hfin 0 (by rw [v00, hAv]; simp [ex4V]) (by rw [z01, hAv]; simp [ex4V])
      (by rw [z02, hAv]; simp [ex4V]) (by rw [z03, hAv]; simp [ex4V])
      (by rw [e04, hAv]; simp [ex4V])
    have f1 := hfin 1 (by rw [z10, hAv]; simp [ex4V]) (by rw [v11, hAv]; simp [ex4V])
      (by rw [z12, hAv]; simp [ex4V]) (by rw [z13, hAv]; simp [ex4V])
      (by rw [e14, hAv]; simp [ex4V])
    have f2 := hfin 2 (by rw [z20, hAv]; simp [ex4V]) (by rw [z21, hAv]; simp [ex4V])
      (by rw [v22, hAv]; simp [ex4V]) (by rw [z23, hAv]; simp [ex4V])
      (by rw [e24, hAv]; simp [ex4V])
    have f3 := hfin 3 (by rw [z30, hAv]; simp [ex4V]) (by rw [z31, hAv]; simp [ex4V])
      (by rw [z32, hAv]; simp [ex4V]) (by rw [v33, hAv]; simp [ex4V])
      (by rw [e34, hAv]; simp [ex4V])
    funext i
    fin_cases i
    · exact f0
    · exact f1
    · exact f2
    · exact f3
