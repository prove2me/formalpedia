-- Prove2me | solution 1 for LawLocalComp.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T15:43:31.366669+00:00
-- url     : https://prove2.me/submissions/78682f4a-e0b2-473d-83ff-27e73dee0cec

import Mathlib
/-
Maryam Mahboub and Mirmahdi Rahgoshay, Optimal Law-Local Compression for
Stochastic Loads, Lemma 5.2, Eq. (18), formalized by Iris Ye.
We use the centered second moment of the bounded part and charge collisions
of distinct large observations by their products divided by the cutoff.
Lean proof by Shannon (OpenAI Codex, GPT-6) with Codex subagents under the
direction of Alexander Richard Towell.
-/

open MeasureTheory

namespace Plateau

theorem coord {ι : Type} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Integrable f μ) (i : ι) :
    Integrable (fun x : ι → ℝ => f (x i)) (Measure.pi fun _ : ι => μ) ∧
      (∫ x : ι → ℝ, f (x i) ∂(Measure.pi fun _ : ι => μ)) = ∫ w, f w ∂μ := by
  have he := measurePreserving_eval (fun _ : ι => μ) i
  refine ⟨he.integrable_comp_of_integrable hf, ?_⟩
  have hfm : AEStronglyMeasurable f ((Measure.pi fun _ : ι => μ).map (Function.eval i)) := by
    rw [he.map_eq]
    exact hf.aestronglyMeasurable
  have hi := integral_map he.measurable.aemeasurable hfm
  rw [he.map_eq] at hi
  exact hi.symm

theorem pair {ι : Type} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Integrable f μ) (i j : ι) (hne : i ≠ j) :
    Integrable (fun x : ι → ℝ => f (x i) * f (x j)) (Measure.pi fun _ : ι => μ) ∧
      (∫ x : ι → ℝ, f (x i) * f (x j) ∂(Measure.pi fun _ : ι => μ)) =
        (∫ w, f w ∂μ)^2 := by
  obtain ⟨hi,ei⟩ := coord μ f hf i
  obtain ⟨hj,ej⟩ := coord μ f hf j
  have hpi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => μ)
    (X := fun _ : ι => f) (fun _ => hf.aemeasurable)
  have hij := hpi.indepFun hne
  refine ⟨hij.integrable_mul hi hj, ?_⟩
  exact (hij.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable
    hj.aestronglyMeasurable).trans (by rw [ei,ej,sq])

end Plateau


namespace Plateau

/-- Low values in Lemma 5.2. The second-moment argument of Eq. (18)
actually bounds the expected excess by 3 a / 4. -/
theorem low_bound {r k : ℕ} (hr : 1 ≤ r) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Integrable f μ) (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ᵐ w ∂μ, 0 ≤ f w ∧ f w ≤ a) (hm : ∫ w, f w ∂μ ≤ 3 / 2)
    (i : Fin k) :
    let P := Measure.pi fun _ : Fin k × Fin r => μ
    let B := fun x : (Fin k × Fin r) → ℝ => max ((∑ j : Fin r, f (x (i,j))) - 2 * (r:ℝ)) 0
    Integrable B P ∧ ∫ x, B x ∂P ≤ 2 * a := by
  intro P B
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  let m := ∫ w, f w ∂μ
  let g := fun w => f w - m
  have hg : Integrable g μ := hf.sub (integrable_const _)
  have hm0 : (∫ w, g w ∂μ) = 0 := by
    unfold g
    rw [integral_sub hf (integrable_const _)]
    simp [m]
  have hmaj : Integrable (fun w => (a-2*m)*f w + m^2) μ :=
    (hf.const_mul _).add (integrable_const _)
  have hle : ∀ᵐ w ∂μ, g w ^ 2 ≤ (a-2*m)*f w + m^2 := by
    filter_upwards [hb] with w hw
    unfold g
    nlinarith only [mul_le_mul_of_nonneg_right hw.2 hw.1]
  have hg2 : Integrable (fun w => g w ^ 2) μ := by
    refine hmaj.mono' ?_ ?_
    · simp only [pow_two]
      exact hg.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · filter_upwards [hle] with w hw
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hvar : (∫ w, g w ^ 2 ∂μ) ≤ 3/2*a := by
    refine (integral_mono_ae hg2 hmaj hle).trans ?_
    rw [integral_add (hf.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (a - 2*m) * m + m^2 ≤ _
    change m ≤ _ at hm
    nlinarith only [mul_le_mul_of_nonneg_left hm ha, sq_nonneg m]
  let U := fun (j : Fin r) (x : Fin k × Fin r → ℝ) => g (x (i,j))
  let V := fun x => ∑ j : Fin r, U j x
  have cross (j l : Fin r) :
      Integrable (fun x => U j x * U l x) P ∧
      (∫ x, U j x * U l x ∂P) = if j=l then (∫ w, g w ^ 2 ∂μ) else 0 := by
    by_cases e : j = l
    · subst l
      rw [if_pos rfl]
      simpa only [U, pow_two] using coord μ _ hg2 (i,j)
    · rw [if_neg e]
      have en : (i,j) ≠ (i,l) := fun h => e (congrArg Prod.snd h)
      simpa only [U, hm0, zero_pow (by decide : (2 : ℕ) ≠ 0)] using pair μ _ hg (i,j) (i,l) en
  have row (j : Fin r) : Integrable (fun x => ∑ l, U j x * U l x) P :=
    integrable_finsetSum _ (fun l _ => (cross j l).1)
  have hsquare : (fun x => V x ^ 2) = fun x => ∑ j, ∑ l, U j x * U l x := by
    funext x
    simp only [V, pow_two]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hV2 : Integrable (fun x => V x ^ 2) P := by
    rw [hsquare]
    exact integrable_finsetSum _ (fun j _ => row j)
  have hV : (∫ x, V x ^ 2 ∂P) ≤ (r:ℝ)*(3/2*a) := by
    rw [hsquare, integral_finsetSum _ (fun j _ => row j)]
    calc
      _ ≤ ∑ _ : Fin r, (3/2*a) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_finsetSum _ (fun l _ => (cross j l).1)]
        simp_rw [fun l => (cross j l).2]
        simpa using hvar
      _ = _ := by simp
  have hsum : Integrable (fun x : Fin k × Fin r → ℝ => ∑ j : Fin r, f (x (i,j))) P :=
    integrable_finsetSum _ (fun j _ => (coord μ _ hf (i,j)).1)
  have hB : Integrable B P :=
    (hsum.sub (integrable_const (2*(r:ℝ)))).sup (integrable_const 0)
  have point (x : Fin k × Fin r → ℝ) : (2*(r:ℝ))*B x ≤ V x ^ 2 := by
    dsimp only [B]
    by_cases he : (∑ j : Fin r, f (x (i,j))) - 2*(r:ℝ) ≤ 0
    · rw [max_eq_right he, mul_zero]
      exact sq_nonneg _
    rw [max_eq_left (le_of_not_ge he)]
    have heq : V x = (∑ j : Fin r, f (x (i,j))) - (r:ℝ)*m := by
      simp [V,U,g,Finset.sum_sub_distrib]
    have hsl : (∑ j : Fin r, f (x (i,j))) - 2*(r:ℝ) ≤ V x - (r:ℝ)/2 := by
      rw [heq]
      change m ≤ _ at hm
      linarith only [mul_le_mul_of_nonneg_left hm hrp.le]
    linarith only [mul_le_mul_of_nonneg_left hsl hrp.le, sq_nonneg (V x - (r:ℝ))]
  refine ⟨hB, le_of_mul_le_mul_left ?_ (show 0 < 2*(r:ℝ) by positivity)⟩
  rw [← integral_const_mul]
  refine (integral_mono (hB.const_mul _) hV2 point).trans (hV.trans ?_)
  nlinarith only [mul_nonneg hrp.le ha]

end Plateau


namespace Plateau

private lemma high_charge {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → ℝ)
    (b c g : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hu : ∀ i, u i = 0 ∨ b ≤ u i)
    (hg : c ≤ g ∧ ∀ i, u i ≤ g) :
    c + (∑ i, u i) - (c * (∑ i, u i) +
      ∑ i, ∑ j ∈ Finset.univ.erase i, u i * u j) / b ≤ g := by
  have h0 (i : ι) : 0 ≤ u i := (hu i).elim (fun h => h.symm.le) (fun h => hb.le.trans h)
  by_cases he : ∃ i, b ≤ u i
  · obtain ⟨i, hi⟩ := he
    have hs : b ≤ ∑ k, u k :=
      hi.trans (Finset.single_le_sum (f := u) (fun k _ => h0 k) (Finset.mem_univ i))
    have hc' := mul_le_mul_of_nonneg_left hs hc
    have hj : b * (∑ j ∈ Finset.univ.erase i, u j) ≤
        ∑ k, ∑ j ∈ Finset.univ.erase k, u k * u j := by
      calc
        _ ≤ u i * ∑ j ∈ Finset.univ.erase i, u j :=
          mul_le_mul_of_nonneg_right hi (Finset.sum_nonneg fun j _ => h0 j)
        _ = ∑ j ∈ Finset.univ.erase i, u i * u j := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.single_le_sum
          (f := fun k => ∑ j ∈ Finset.univ.erase k, u k * u j)
          (fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (h0 k) (h0 j)) (Finset.mem_univ i)
    rw [sub_le_comm, le_div_iff₀ hb]
    have ht := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
    calc
      _ ≤ (c + ∑ j ∈ Finset.univ.erase i, u j) * b :=
        mul_le_mul_of_nonneg_right (by linarith only [ht, hg.2 i]) hb.le
      _ ≤ _ := by linarith only [hc', hj]
  · have hz : ∀ i, u i = 0 := fun i => (hu i).resolve_right fun hi => he ⟨i,hi⟩
    simpa [hz] using hg.1

theorem high_bound {ι : Type} [Fintype ι] [Nonempty ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Integrable f μ) (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (hhi : ∀ᵐ w ∂μ, f w = 0 ∨ b ≤ f w) (hm : ∫ w, f w ∂μ ≤ 2)
    (G : (ι → ℝ) → ℝ) (hG : Integrable G (Measure.pi fun _ : ι => μ))
    (hdom : ∀ᵐ x ∂(Measure.pi fun _ : ι => μ), c ≤ G x ∧ ∀ i, f (x i) ≤ G x) :
    c + Fintype.card ι * (∫ w, f w ∂μ) -
        (c * Fintype.card ι * 2 + (Fintype.card ι : ℝ)^2 * 4) / b ≤
      ∫ x, G x ∂(Measure.pi fun _ : ι => μ)
    := by
  classical
  let P := Measure.pi fun _ : ι => μ
  let A (x : ι → ℝ) := ∑ i, f (x i)
  let B (i : ι) (x : ι → ℝ) := ∑ j ∈ Finset.univ.erase i, f (x i) * f (x j)
  let S (x : ι → ℝ) := ∑ i, B i x
  have hfi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x : ι → ℝ => f (x i)) P := (coord μ f hf i).1
  have hA : Integrable A P :=
    integrable_finsetSum Finset.univ (f := fun i (x : ι → ℝ) => f (x i)) hfi
  have eA : (∫ x, A x ∂P) = Fintype.card ι * (∫ w, f w ∂μ) := by
    unfold A
    rw [integral_finsetSum Finset.univ (f := fun i (x : ι → ℝ) => f (x i)) hfi]
    change (∑ i : ι, ∫ x : ι → ℝ, f (x i) ∂(Measure.pi fun _ : ι => μ)) = _
    simp_rw [fun i : ι => (coord μ f hf i).2]
    simp
  have hpair (i j : ι) (hj : j ∈ Finset.univ.erase i) :
      Integrable (fun x : ι → ℝ => f (x i) * f (x j)) P :=
    (pair μ f hf i j (Finset.mem_erase.mp hj).1.symm).1
  have hB (i : ι) (_ : i ∈ Finset.univ) : Integrable (B i) P :=
    integrable_finsetSum (Finset.univ.erase i) (f := fun j (x : ι → ℝ) => f (x i) * f (x j))
      (hpair i)
  have hS : Integrable S P := integrable_finsetSum Finset.univ (f := B) hB
  have hm0 : 0 ≤ ∫ w, f w ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hhi] with w hw
    exact hw.elim (fun h => h.symm.le) (fun h => hb.le.trans h)
  have hB' (i : ι) : (∫ x, B i x ∂P) ≤ (Fintype.card ι : ℝ) * 4 := by
    unfold B
    rw [integral_finsetSum (Finset.univ.erase i)
      (f := fun j (x : ι → ℝ) => f (x i) * f (x j)) (hpair i)]
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (4:ℝ) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact (pair μ f hf i j (Finset.mem_erase.mp hj).1.symm).2.le.trans
          (by nlinarith only [hm, hm0])
      _ ≤ ∑ _j : ι, (4:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => by norm_num)
      _ = _ := by simp
  have hS' : (∫ x, S x ∂P) ≤ (Fintype.card ι : ℝ)^2 * 4 := by
    unfold S
    rw [integral_finsetSum Finset.univ (f := B) hB]
    calc
      _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * 4 := Finset.sum_le_sum fun i _ => hB' i
      _ = _ := by simp [sq, mul_assoc]
  have hall : ∀ᵐ x ∂P, ∀ i, f (x i) = 0 ∨ b ≤ f (x i) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => μ) (i := i)).eventually hhi
  have hcA : Integrable (fun x => c + A x) P := (integrable_const _).add hA
  have hmul : Integrable (fun x => c * A x) P := hA.const_mul _
  have hsum : Integrable (fun x => c * A x + S x) P := hmul.add hS
  have hdiv : Integrable (fun x => (c * A x + S x) / b) P := hsum.div_const b
  have hdiff : Integrable (fun x => c + A x - (c * A x + S x) / b) P := hcA.sub hdiv
  have hle : (∫ x, c + A x - (c * A x + S x) / b ∂P) ≤ ∫ x, G x ∂P := by
    apply integral_mono_ae hdiff hG
    filter_upwards [hall, hdom] with x hx hg
    exact high_charge (fun i => f (x i)) b c (G x) hb hc hx hg
  rw [integral_sub hcA hdiv, integral_add (integrable_const _) hA,
    integral_div, integral_add hmul hS, integral_const_mul, eA, integral_const,
    probReal_univ, one_smul] at hle
  apply le_trans _ hle
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hb.le
  apply add_le_add _ hS'
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Plateau


open Plateau

set_option maxHeartbeats 420000 in
theorem solution (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (hnn : μ (Set.Iio 0) = 0) (hint : MeasureTheory.Integrable (fun w : ℝ => w) μ)
    (hW : ∫ w, w ∂μ ≤ 3 / 2) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hgap : μ (Set.Ioo a b) = 0)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hb : 2 * (r : ℝ) ≤ b) :
    -8 * (k : ℝ) ^ 2 * r / b ≤
        (1 / (r : ℝ)) * (∫ x, max (⨆ i : Fin k, ∑ j : Fin r, x (i, j)) (2 * (r : ℝ))
            ∂(MeasureTheory.Measure.pi fun _ : Fin k × Fin r => μ)) -
          (2 + k * ∫ w in Set.Ici b, w ∂μ) ∧
      (1 / (r : ℝ)) * (∫ x, max (⨆ i : Fin k, ∑ j : Fin r, x (i, j)) (2 * (r : ℝ))
            ∂(MeasureTheory.Measure.pi fun _ : Fin k × Fin r => μ)) -
          (2 + k * ∫ w in Set.Ici b, w ∂μ) ≤ 2 * k * a / r := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have bp : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) hr') hb
  let L := (Set.Iic a).indicator (fun w : ℝ => w)
  let H := (Set.Ici b).indicator (fun w : ℝ => w)
  have hL : Integrable L μ := hint.indicator measurableSet_Iic
  have hH : Integrable H μ := hint.indicator measurableSet_Ici
  have nn : ∀ᵐ w ∂μ, 0 ≤ w := by
    rw [ae_iff]
    convert hnn using 2
    ext w
    simp
  have gap : ∀ᵐ w ∂μ, ¬(a < w ∧ w < b) := by
    rw [ae_iff]
    convert hgap using 2
    ext w
    simp
  have parts : ∀ᵐ w ∂μ, (0 ≤ L w ∧ L w ≤ a) ∧ (H w = 0 ∨ b ≤ H w) ∧
      0 ≤ H w ∧ w = L w + H w := by
    filter_upwards [nn, gap] with w hw hg
    by_cases h : w ≤ a
    · have lt := h.trans_lt hab
      simp [L, H, h, lt.not_ge, hw]
    · have ge : b ≤ w := le_of_not_gt fun e => hg ⟨lt_of_not_ge h,e⟩
      simp [L, H, h, ge, hw, ha]
  have hLm : ∫ w, L w ∂μ ≤ 3 / 2 := by
    refine (integral_mono_ae hL hint ?_).trans hW
    filter_upwards [parts] with w hw
    change L w ≤ w
    exact le_trans (le_add_of_nonneg_right hw.2.2.1) hw.2.2.2.ge
  have hHm : ∫ w, H w ∂μ ≤ 2 := by
    refine (integral_mono_ae hH hint ?_).trans (hW.trans (by norm_num))
    filter_upwards [parts] with w hw
    change H w ≤ w
    exact le_trans (le_add_of_nonneg_left hw.1.1) hw.2.2.2.ge
  let P := Measure.pi fun _ : Fin k × Fin r => μ
  let m := ∫ w, H w ∂μ
  have me : m = ∫ w in Set.Ici b, w ∂μ := integral_indicator measurableSet_Ici
  let G := fun x : Fin k × Fin r → ℝ =>
    max (⨆ i : Fin k, ∑ j : Fin r, x (i,j)) (2 * (r:ℝ))
  let B := fun (i : Fin k) (x : Fin k × Fin r → ℝ) =>
    max ((∑ j : Fin r, L (x (i,j))) - 2 * (r:ℝ)) 0
  let total := fun x : Fin k × Fin r → ℝ => ∑ u, H (x u)
  let err := fun x : Fin k × Fin r → ℝ => ∑ i, B i x
  have hB (i : Fin k) : Integrable (B i) P ∧ ∫ x, B i x ∂P ≤ 2*a :=
    low_bound hr μ L hL a ha (parts.mono fun w hw => hw.1) hLm i
  have hT (u : Fin k × Fin r) : Integrable (fun x => H (x u)) P ∧
      (∫ x, H (x u) ∂P) = m := coord μ H hH u
  have ht : Integrable total P :=
    integrable_finsetSum _ (f := fun (u : Fin k × Fin r) (x : Fin k × Fin r → ℝ) => H (x u)) fun u _ => (hT u).1
  have he : Integrable err P :=
    integrable_finsetSum _ (f := B) fun i _ => (hB i).1
  have et : (∫ x, total x ∂P) = (k:ℝ)*r*m := by
    unfold total
    rw [integral_finsetSum _ (f := fun (u : Fin k × Fin r) (x : Fin k × Fin r → ℝ) => H (x u)) (fun u _ => (hT u).1)]
    simp [(fun u => (hT u).2), Fintype.card_prod]
  have ee : (∫ x, err x ∂P) ≤ (k:ℝ)*(2*a) := by
    unfold err
    rw [integral_finsetSum _ (f := B) (fun i _ => (hB i).1)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hB i).2)
  have each : ∀ᵐ x ∂P, ∀ u, 0 ≤ L (x u) ∧ 0 ≤ H (x u) ∧ x u = L (x u) + H (x u) := by
    refine ae_all_iff.mpr fun u => ?_
    have hp : ∀ᵐ w ∂μ, 0 ≤ L w ∧ 0 ≤ H w ∧ w = L w + H w :=
      parts.mono fun w hw => ⟨hw.1.1, hw.2.2⟩
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k × Fin r => μ) (i := u)).eventually hp
  have hupper : ∀ᵐ x ∂P, G x ≤ 2*(r:ℝ) + total x + err x := by
    filter_upwards [each] with x hx
    have nnH (i : Fin k) : 0 ≤ ∑ j : Fin r, H (x (i,j)) :=
      Finset.sum_nonneg (fun _ _ => (hx _).2.1)
    have nnB (i : Fin k) : 0 ≤ B i x := le_max_right _ _
    apply max_le
    · refine ciSup_le fun i => ?_
      have hh : (∑ j : Fin r, H (x (i,j))) ≤ total x := by
        unfold total
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (fun u _ => nnH u) (Finset.mem_univ i)
      have hl : (∑ j : Fin r, L (x (i,j))) - 2 * (r:ℝ) ≤ err x :=
        (le_max_left _ _).trans (show B i x ≤ err x from
          Finset.single_le_sum (f := fun u => B u x) (fun u _ => nnB u) (Finset.mem_univ i))
      have eq : (∑ j : Fin r, x (i,j)) =
          (∑ j : Fin r, L (x (i,j))) + ∑ j : Fin r, H (x (i,j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => (hx _).2.2)
      linarith only [hh,hl,eq]
    · have nt : 0 ≤ total x := Finset.sum_nonneg fun _ _ => (hx _).2.1
      have ne : 0 ≤ err x := Finset.sum_nonneg fun i _ => nnB i
      exact (le_add_of_nonneg_right nt).trans (le_add_of_nonneg_right ne)
  have kc : Integrable (fun _ : Fin k × Fin r → ℝ => 2*(r:ℝ)) P := integrable_const _
  have up : Integrable (fun x => 2*(r:ℝ) + total x + err x) P := (kc.add ht).add he
  have meas : Measurable G := by
    unfold G
    exact (Measurable.iSup fun i => by fun_prop).max measurable_const
  have hi : Integrable G P := by
    refine up.mono' meas.aestronglyMeasurable ?_
    filter_upwards [hupper] with x hx
    have ng : 0 ≤ G x := le_trans (by positivity : 0 ≤ 2*(r:ℝ)) (le_max_right _ _)
    rwa [Real.norm_eq_abs, abs_of_nonneg ng]
  have hu : (∫ x, G x ∂P) ≤ 2*(r:ℝ) + (k:ℝ)*r*m + (k:ℝ)*(2*a) := by
    refine (integral_mono_ae hi up hupper).trans ?_
    rw [integral_add (show Integrable (fun x => 2*(r:ℝ) + total x) P from kc.add ht) he,
       integral_add kc ht, integral_const, et]
    simp only [probReal_univ, one_smul]
    exact add_le_add_right ee _
  have hd : ∀ᵐ x ∂P, 2*(r:ℝ) ≤ G x ∧ ∀ u, H (x u) ≤ G x := by
    filter_upwards [each] with x hx
    refine ⟨le_max_right _ _, ?_⟩
    rintro ⟨i,j⟩
    have ns (u : Fin k × Fin r) : 0 ≤ x u :=
      (add_nonneg (hx u).1 (hx u).2.1).trans_eq (hx u).2.2.symm
    have xy : H (x (i,j)) ≤ x (i,j) :=
      (le_add_of_nonneg_left (hx _).1).trans_eq (hx _).2.2.symm
    have row : x (i,j) ≤ ∑ t : Fin r, x (i,t) :=
      Finset.single_le_sum (f := fun t => x (i,t)) (fun t _ => ns _) (Finset.mem_univ j)
    exact xy.trans (row.trans ((le_ciSup (Set.finite_range (fun u : Fin k => ∑ t : Fin r, x (u,t))).bddAbove i).trans
      (le_max_left _ _)))
  have bound := high_bound μ H hH b (2*(r:ℝ)) bp (by positivity)
    (parts.mono fun w hw => hw.2.1) hHm G hi hd
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at bound
  let z := ∫ x, G x ∂P
  change (2*(r:ℝ)) + (k:ℝ)*r*m - (2*(r:ℝ)*(k*r)*2 + ((k:ℝ)*r)^2*4)/b ≤ z at bound
  rw [← me]
  change -8 * (k:ℝ)^2 * r / b ≤ 1/(r:ℝ) * z - (2+k*m) ∧
      1/(r:ℝ) * z - (2+k*m) ≤ 2*k*a/r
  rw [one_div, inv_mul_eq_div]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hr']
    refine le_trans ?_ bound
    field_simp
    have ineq : 0 ≤ (k:ℝ)*((k:ℝ)-1)*(r:ℝ) := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk')) hr'.le
    linarith only [ineq]
  · rw [sub_le_iff_le_add,div_le_iff₀ hr']
    refine le_trans hu ?_
    exact le_of_eq (by field_simp; ring)
