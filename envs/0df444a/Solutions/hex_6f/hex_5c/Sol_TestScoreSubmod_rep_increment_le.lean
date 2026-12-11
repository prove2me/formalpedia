-- Prove2me | solution 1 for TestScoreSubmod.rep_increment_le
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:04:34.60197+00:00
-- url     : https://prove2.me/submissions/70fd74ff-a55c-465a-9dcf-5a3b5233c68e

import Definitions.hex_8d.hex_a3.Def_TestScoreSubmod_IsSubmodularValue
import Definitions.hex_99.hex_be.Def_TestScoreSubmod_IsSymmetricValue
import Definitions.hex_bb.hex_c3.Def_TestScoreSubmod_repScore

open scoped NNReal BigOperators
open MeasureTheory TestScoreSubmod

private def zeroOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ≥0) : ι → ℝ≥0 :=
  fun a => if a ∈ s then 0 else x a

-- The loss from removing all of s dominates the sum of the individual losses.
private theorem sum_removal_le {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ≥0) → ℝ} (hsub : IsSubmodularValue F) (x : ι → ℝ≥0) (s : Finset ι) :
    ∑ j ∈ s, (F x - F (zeroOn {j} x)) ≤ F x - F (zeroOn s x) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : zeroOn ∅ x = x := by
      funext a
      simp [zeroOn]
    simp [h]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hsup : zeroOn {j} x ⊔ zeroOn s x = x := by
      funext a
      by_cases h : a = j
      · subst a
        simp [zeroOn, hj]
      · by_cases ha : a ∈ s <;> simp [zeroOn, h, ha]
    have hinf : zeroOn {j} x ⊓ zeroOn s x = zeroOn (insert j s) x := by
      funext a
      by_cases h : a = j <;> by_cases ha : a ∈ s <;> simp [zeroOn, h, ha]
    have h := hsub (zeroOn {j} x) (zeroOn s x)
    rw [hsup, hinf] at h
    linarith

private theorem measurable_pad (n k : ℕ) :
    Measurable (pad : (Fin k → ℝ≥0) → (Fin n → ℝ≥0)) := by
  refine measurable_pi_lambda _ fun a => ?_
  by_cases ha : a.val < k
  · simpa only [pad, dif_pos ha] using measurable_pi_apply (⟨a.val, ha⟩ : Fin k)
  · simpa only [pad, dif_neg ha] using
      (measurable_const : Measurable (fun _ : Fin k → ℝ≥0 => (0 : ℝ≥0)))

private theorem padded_symmetric {n k : ℕ} (hk : k ≤ n)
    {g : (Fin n → ℝ≥0) → ℝ} (hsym : IsSymmetricValue g) :
    IsSymmetricValue (fun y : Fin k → ℝ≥0 => g (pad y)) := by
  intro σ y
  let emb := Fin.castLEEmb hk
  let τ := σ.viaFintypeEmbedding emb
  have hpad : pad (y ∘ σ) = (pad y : Fin n → ℝ≥0) ∘ τ := by
    funext a
    by_cases ha : a.val < k
    · let b : Fin k := ⟨a.val, ha⟩
      have hab : a = emb b := Fin.ext rfl
      have hτ : τ a = emb (σ b) := by
        rw [hab]
        exact Equiv.Perm.viaFintypeEmbedding_apply_image σ emb b
      simp [Function.comp_apply, pad, ha, hτ, emb, b]
    · have ha' : a ∉ Set.range emb := by
        rintro ⟨b, rfl⟩
        exact ha b.isLt
      have hτ : τ a = a := Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ emb ha'
      simp [Function.comp_apply, pad, hτ, ha]
  change g (pad (y ∘ σ)) = g (pad y)
  rw [hpad]
  exact hsym τ (pad y)

theorem solution {m r : ℕ} (hr : r + 1 ≤ m + 1)
    (g : (Fin (m + 1) → ℝ≥0) → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hmeas : Measurable g)
    (hsym : IsSymmetricValue g) (hmono : Monotone g) (hsub : IsSubmodularValue g)
    (P : Fin (m + 1) → Measure ℝ≥0) (i : Fin (m + 1)) [IsProbabilityMeasure (P i)]
    (hint : Integrable (fun y : Fin (r + 1) → ℝ≥0 => g (pad y))
      (Measure.pi fun _ : Fin (r + 1) => P i)) :
    repScore g P (r + 1) i - repScore g P r i ≤ repScore g P (r + 1) i / ((r : ℝ) + 1) := by
  classical
  let F (y : Fin (r + 1) → ℝ≥0) := g (pad y)
  let μ (k : ℕ) := Measure.pi fun _ : Fin k => P i
  let G (j : Fin (r + 1)) (y : Fin (r + 1) → ℝ≥0) := F (zeroOn {j} y)
  have hFsym : IsSymmetricValue F := padded_symmetric hr hsym
  have hFsub : IsSubmodularValue F := by
    intro x y
    have hsup : pad (x ⊔ y) = ((pad x : Fin (m + 1) → ℝ≥0) ⊔ pad y) := by
      funext a
      by_cases ha : a.val < r + 1 <;> simp [pad, ha]
    have hinf : pad (x ⊓ y) = ((pad x : Fin (m + 1) → ℝ≥0) ⊓ pad y) := by
      funext a
      by_cases ha : a.val < r + 1 <;> simp [pad, ha]
    simpa only [F, hsup, hinf] using hsub (pad x) (pad y)
  have hGint (j) : Integrable (G j) (μ (r + 1)) := by
    have hzero : Measurable (zeroOn {j} : (Fin (r + 1) → ℝ≥0) → _) := by
      refine measurable_pi_lambda _ fun a => ?_
      by_cases ha : a = j
      · simp [zeroOn, ha]
      · simpa [zeroOn, ha] using measurable_pi_apply a
    refine Integrable.mono' hint ((hmeas.comp (measurable_pad (m + 1) (r + 1))).comp
      hzero).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
    apply hmono
    intro a
    by_cases ha : a.val < r + 1
    · simp only [pad, dif_pos ha, zeroOn]
      split_ifs <;> simp
    · simp [pad, ha]
  let last := Fin.last r
  let dropLast (y : Fin (r + 1) → ℝ≥0) (a : Fin r) := y a.castSucc
  have hdrop : MeasurePreserving dropLast (μ (r + 1)) (μ r) := by
    have h := measurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => P i) last)
    convert h using 1
    funext y a
    change y a.castSucc = y (last.succAbove a)
    simp [last]
  have hlast (y) : G last y = g (pad (dropLast y)) := by
    apply congrArg g
    funext a
    by_cases ha : a.val < r
    · have hne : (⟨a.val, by omega⟩ : Fin (r + 1)) ≠ last := by
        intro he
        have := congrArg Fin.val he
        simp [last] at this
        omega
      simp [zeroOn, pad, ha, show a.val < r + 1 by omega, hne, dropLast]
    · by_cases hb : a.val < r + 1
      · have he : (⟨a.val, hb⟩ : Fin (r + 1)) = last := Fin.ext (by simp [last]; omega)
        simp [zeroOn, pad, ha, hb, he]
      · simp [pad, ha, hb]
  have hlastInt : (∫ y, G last y ∂μ (r + 1)) = repScore g P r i := by
    simp_rw [hlast]
    have h := integral_map (μ := μ (r + 1)) (f := fun y => g (pad y)) hdrop.measurable.aemeasurable
      (hmeas.comp (measurable_pad (m + 1) r)).aestronglyMeasurable
    rw [hdrop.map_eq] at h
    exact h.symm
  have hGscore (j) : (∫ y, G j y ∂μ (r + 1)) = repScore g P r i := by
    let σ := Equiv.swap last j
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (r + 1) => ℝ≥0) σ.symm
    have he : MeasurePreserving e (μ (r + 1)) (μ (r + 1)) :=
      measurePreserving_piCongrLeft (fun _ : Fin (r + 1) => P i) σ.symm
    have hswap (y) : zeroOn {last} (e y) = zeroOn {j} y ∘ σ := by
      funext a
      have happ : e y a = y (σ a) := by
        change (Equiv.piCongrLeft (fun _ : Fin (r + 1) => ℝ≥0) σ.symm y) a = _
        simp [Equiv.piCongrLeft_apply]
      have hσ : σ a = j ↔ a = last := by
        have hs : σ last = j := Equiv.swap_apply_left last j
        rw [← hs, σ.injective.eq_iff]
      simp [zeroOn, Function.comp_apply, happ, hσ]
    calc
      (∫ y, G j y ∂μ (r + 1)) = ∫ y, G last (e y) ∂μ (r + 1) := by
        apply integral_congr_ae
        filter_upwards [] with y
        change F (zeroOn {j} y) = F (zeroOn {last} (e y))
        rw [hswap]
        exact (hFsym σ (zeroOn {j} y)).symm
      _ = ∫ y, G last y ∂μ (r + 1) := he.integral_comp' _
      _ = _ := hlastInt
  have hpoint (y) : ∑ j : Fin (r + 1), (F y - G j y) ≤ F y := by
    refine (sum_removal_le hFsub y Finset.univ).trans ?_
    exact sub_le_self _ (hg0 _)
  have hdiff (j) : Integrable (fun y => F y - G j y) (μ (r + 1)) := hint.sub (hGint j)
  have hsum : (∑ j : Fin (r + 1), (repScore g P (r + 1) i - repScore g P r i)) ≤
      repScore g P (r + 1) i := by
    calc
      _ = ∑ j : Fin (r + 1), ∫ y, (F y - G j y) ∂μ (r + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_sub hint (hGint j), hGscore j]
        rfl
      _ = ∫ y, (∑ j : Fin (r + 1), (F y - G j y)) ∂μ (r + 1) :=
        (integral_finsetSum _ fun j _ => hdiff j).symm
      _ ≤ _ := integral_mono (integrable_finsetSum _ fun j _ => hdiff j) hint hpoint
  apply (le_div_iff₀ (by positivity : 0 < (r : ℝ) + 1)).2
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_comm] using hsum
