-- Prove2me | solution 1 for ProphetLDP.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:31.575774+00:00
-- url     : https://prove2.me/submissions/526ed2fd-4ec3-4a03-9c48-a13b01e09c7e

import Theorems.hex_38.hex_2f.Thm_ProphetLDP_theorem_4_4
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V

open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal

private def shift {n : ℕ} (t : WithTop (Fin (n+1))) : WithTop (Fin n) :=
  t.elim ⊤ (Fin.cases ⊤ (fun j => ↑j))

private lemma shift_hit {n : ℕ} (t : WithTop (Fin (n+1))) (i : Fin n) :
    shift t = ↑i ↔ t = ↑i.succ := by
  induction t with
  | top => change (⊤ : WithTop (Fin n)) = ↑i ↔ (⊤ : WithTop (Fin (n+1))) = ↑i.succ; simp
  | coe k =>
    cases k using Fin.cases with
    | zero => change (⊤ : WithTop (Fin n)) = ↑i ↔ ((0:Fin (n+1)) : WithTop (Fin (n+1))) = ↑i.succ; simp
    | succ j => change (↑j : WithTop (Fin n)) = ↑i ↔ (↑j.succ : WithTop (Fin (n+1))) = ↑i.succ; simp

private lemma head_event {n : ℕ} {S O : Type*} [MeasurableSpace O] (g : S → O)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1)))
    (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) :
    ∃ D : Set O, MeasurableSet D ∧ ∀ ω, τ ω = ↑(0 : Fin (n+1)) ↔ g (ω 0) ∈ D := by
  have he := hτ 0
  have hle : obsUpTo (fun i (ω : Fin (n+1) → S) => g (ω i)) 0 ≤
      MeasurableSpace.comap (fun ω : Fin (n+1) → S => g (ω 0)) inferInstance := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    obtain rfl := nonpos_iff_eq_zero.mp hj
    exact le_rfl
  obtain ⟨D, hD, hd⟩ := hle _ he
  exact ⟨D,hD, fun ω => (Set.ext_iff.mp hd ω).symm⟩

private lemma tail_rule {n : ℕ} {S O : Type*} [MeasurableSpace O] (g : S → O)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1)))
    (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) (a : S) :
    IsStoppingRule (fun i ω => g (ω i)) (fun ω : Fin n → S => shift (τ (Fin.cons a ω))) := by
  intro i
  simp only [shift_hit]
  have he := hτ i.succ
  have hm : MeasurableSpace.comap (Fin.cons a) (obsUpTo (fun j (ω : Fin (n+1) → S) => g (ω j)) i.succ)
      ≤ obsUpTo (fun j (ω : Fin n → S) => g (ω j)) i := by
    unfold obsUpTo
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun j => iSup_le fun hj => ?_
    cases j using Fin.cases with
    | zero =>
      apply Measurable.comap_le
      exact measurable_const (a := g a)
    | succ j => exact le_iSup_of_le j (le_iSup_of_le (Fin.succ_le_succ_iff.mp hj) le_rfl)
  exact hm _ ⟨_,he,rfl⟩

private lemma stop_meas {n : ℕ} {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {g : S → O} (hg : Measurable g) {X : S → ℝ≥0} (hX : Measurable X)
    {τ : (Fin n → S) → WithTop (Fin n)} (hτ : IsStoppingRule (fun i ω => g (ω i)) τ) :
    Measurable (stopped (fun i ω => X (ω i)) τ) := by
  unfold stopped
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite _ (measurable_coe_nnreal_ennreal.comp (hX.comp (measurable_pi_apply i))) measurable_const
  apply (show obsUpTo (fun j (ω : Fin n → S) => g (ω j)) i ≤ (inferInstance : MeasurableSpace (Fin n → S)) from ?_) _ (hτ i)
  exact iSup_le fun j => iSup_le fun _ => (hg.comp (measurable_pi_apply j)).comap_le

private lemma uncons_pay {n : ℕ} {S : Type*} (X : S → ℝ≥0)
    (τ : (Fin (n+1) → S) → WithTop (Fin (n+1))) (a : S) (u : Fin n → S) :
    stopped (fun j ω => X (ω j)) τ (Fin.cons a u) =
      if τ (Fin.cons a u) = ↑(0 : Fin (n+1)) then (X a : ℝ≥0∞) else
        stopped (fun j ω => X (ω j)) (fun ω => shift (τ (Fin.cons a ω))) u := by
  simp only [stopped,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,shift_hit]
  split <;> simp_all

open Classical in
private theorem bound {n : ℕ} {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {g : S → O} (hg : Measurable g) {X : S → ℝ≥0} (hX : Measurable X)
    (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (v : ℕ → ℝ≥0∞) (step : ∀ (i : Fin n) (D : Set O), MeasurableSet D →
      (∫⁻ x, if g x ∈ D then (X x : ℝ≥0∞) else v (i.val+1) ∂μ i) ≤ v i.val)
    (τ : (Fin n → S) → WithTop (Fin n)) (hτ : IsStoppingRule (fun j ω => g (ω j)) τ) :
    (∫⁻ ω, stopped (fun j ω => X (ω j)) τ ω ∂Measure.pi μ) ≤ v 0 := by
  induction n generalizing v with
  | zero => simp [stopped]
  | succ n ih =>
    let ν : Fin n → Measure S := fun i => μ i.succ
    haveI (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    obtain ⟨D,hD,hstop⟩ := head_event g τ hτ
    let f (p : S × (Fin n → S)) := stopped (fun j ω => X (ω j)) τ (Fin.cons p.1 p.2)
    have hm : Measurable f := by
      apply (stop_meas hg hX hτ).comp
      apply measurable_pi_lambda
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd
    apply le_trans _ (step 0 D hD)
    calc
      _ = ∫⁻ p, f p ∂(μ 0).prod (Measure.pi ν) := by
        have he := (measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv f
        simp [f,ν,MeasurableEquiv.piFinSuccAbove,Fin.zero_succAbove] at he ⊢
        convert! he.symm using 1
      _ ≤ _ := by
        rw [lintegral_prod f hm.aemeasurable]
        apply lintegral_mono
        intro a
        simp only [f, uncons_pay, hstop, Fin.cons_zero]
        by_cases ha : g a ∈ D
        · simp [ha]
        · simp only [ha, if_false]
          exact ih ν (fun j => v (j+1)) (fun i => step i.succ) _ (tail_rule g τ hτ a)

open Classical in
private theorem bound_seq (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) :
    V F ≤ (ENNReal.ofReal (Real.exp (-ε)) * ((n-1 : ℕ) : ℝ≥0∞) + 1) * Wseq ε F 0 := by
  let γ := ENNReal.ofReal (Real.exp (-ε))
  let P := ENNReal.ofReal (Real.exp ε / (1+Real.exp ε))
  have he := Real.exp_pos ε
  have hinv : (γ+1)*P = 1 := by
    dsimp [γ,P]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one,
      ← ENNReal.ofReal_mul (by positivity),Real.exp_neg]
    congr 1
    field_simp
  have hh (x w : ℝ≥0∞) : max x w ≤ (γ+1)*phi ε x w := by
    calc
      _ = ((γ+1)*P)*max x w := by rw [hinv, one_mul]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (le_add_right le_rfl) _
  let k (j : ℕ) := γ * ((n-1-j : ℕ) : ℝ≥0∞)
  let v (j : ℕ) := (k j+1)*Wseq ε F j
  haveI (i : Fin n) : IsProbabilityMeasure (F i) := (hF i).1
  unfold V
  refine iSup_le fun τ => iSup_le fun ht => ?_
  change _ ≤ v 0
  apply bound (g := id) measurable_id (X := id) measurable_id F v _ τ ht
  intro i D hD
  let j := i.val
  let w := Wseq ε F (j+1)
  let b := Wseq ε F j
  have hb : b = max (max (mean (F i)) w) (∫⁻ x, phi ε x w ∂F i) := by
    dsimp only [b]; rw [Wseq,dif_pos i.isLt]
  have hw : w ≤ b := hb ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hφ : (∫⁻ x, phi ε x w ∂F i) ≤ b := hb ▸ le_max_right _ _
  by_cases hj : j+1 = n
  · have hzero : w = 0 := by dsimp [w]; rw [Wseq, dif_neg (by omega)]
    have hv : v (i.val+1) = 0 := by change (_+1)*w = 0; rw [hzero,mul_zero]
    have hk : k j = 0 := by dsimp only [k]; rw [show n-1-j = 0 by omega, Nat.cast_zero,mul_zero]
    calc
      _ ≤ mean (F i) := lintegral_mono fun x => by simp only [id_eq, hv]; split <;> simp
      _ ≤ b := hb ▸ (le_max_left _ _).trans (le_max_left _ _)
      _ = v i.val := by change b = (k j+1)*b; rw [hk,zero_add,one_mul]
  · have hj' : j < n := i.isLt
    have hk : k j = k (j+1)+γ := by
      dsimp only [k]; rw [show n-1-j = (n-1-(j+1))+1 by omega, Nat.cast_add_one,mul_add,mul_one]
    calc
      _ ≤ ∫⁻ x, k (j+1)*w + (γ+1)*phi ε x w ∂F i := by
        apply lintegral_mono
        intro x
        dsimp only [id_eq]
        split
        · exact ((le_max_left _ _).trans (hh _ _)).trans (le_add_left le_rfl)
        · change (k (j+1)+1)*w ≤ _
          rw [add_mul, one_mul]
          exact add_le_add_right ((le_max_right _ _).trans (hh _ _)) _
      _ = k (j+1)*w + (γ+1)*(∫⁻ x, phi ε x w ∂F i) := by
        rw [lintegral_add_left measurable_const,lintegral_const_mul' (γ+1) _ (by simp [γ])]
        simp
      _ ≤ k (j+1)*b + (γ+1)*b := by gcongr
      _ = v i.val := by change _ = (k j+1)*b; rw [hk,add_assoc]; exact (add_mul _ _ _).symm

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) :
    ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)) * V F ≤ W ε F := by
  let c := Real.exp ε / ((n:ℝ)-1+Real.exp ε)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_pos ε
  have hden : 0 < (n:ℝ)-1+Real.exp ε := by linarith
  have hc : 0 ≤ c := (div_pos he hden).le
  have hreal : c*(Real.exp (-ε)*((n-1:ℕ):ℝ)+1) = 1 := by
    dsimp [c]
    rw [Nat.cast_sub hn, Nat.cast_one,Real.exp_neg]
    field_simp
  have heq := congrArg ENNReal.ofReal hreal
  simp only [ENNReal.ofReal_mul hc, ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) zero_le_one,
    ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_natCast, ENNReal.ofReal_one] at heq
  rw [(theorem_4_4 ε hε F hF).2.2.2]
  change ENNReal.ofReal c * _ ≤ _
  apply (mul_le_mul_right (bound_seq ε hε F hF) _).trans
  rw [← mul_assoc,heq,one_mul]
