-- Prove2me | solution 1 for GivenDegreeSeq.MLE.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T03:51:54.381744+00:00
-- url     : https://prove2.me/submissions/1bf1fe5a-7c8f-4f48-ad2f-5cfa3461208d

import Mathlib
import Definitions.hex_6a.hex_d9.Def_GivenDegreeSeq_MLE_BetaModel
import Theorems.hex_ab.hex_ac.Thm_GivenDegreeSeq_MeanPolytope_theorem_1_4
import Theorems.hex_c9.hex_ad.Thm_GivenDegreeSeq_MeanPolytope_expected_degree_eq_g
import Theorems.hex_70.hex_37.Thm_GivenDegreeSeq_MLE_theorem_1_5
import Theorems.hex_7d.hex_d4.Thm_GivenDegreeSeq_MLE_x0_sub_x1_at_beta
open scoped BigOperators
open GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- Lemma 4.2's deterministic comparison: uniform degree error ε
costs at most n ε of slack, simultaneously for every test set. -/
theorem slack_lower_of_uniform_error {n : ℕ} (e d : Fin n → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ i, |d i - e i| ≤ ε) (B : Finset (Fin n)) :
    slack e B - (n : ℝ) * ε ≤ slack d B := by
  have hmin (i : Fin n) : min (e i) (B.card : ℝ) - ε ≤ min (d i) (B.card : ℝ) := by
    refine le_min ?_ ?_
    · linarith [(abs_le.mp (h i)).1, min_le_left (e i) (B.card : ℝ)]
    · linarith [min_le_right (e i) (B.card : ℝ)]
  have hs : (∑ i ∈ Bᶜ, (min (e i) (B.card : ℝ) - ε)) ≤
      ∑ i ∈ Bᶜ, min (d i) (B.card : ℝ) :=
    Finset.sum_le_sum (fun i _ => hmin i)
  have ht : (∑ i ∈ B, d i) ≤ ∑ i ∈ B, (e i + ε) :=
    Finset.sum_le_sum (fun i _ => by linarith [(abs_le.mp (h i)).2])
  rw [Finset.sum_sub_distrib] at hs
  rw [Finset.sum_add_distrib] at ht
  have hc := Finset.sum_add_sum_compl B (fun _ : Fin n => ε)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hs ht hc
  unfold slack
  linarith only [hs, ht, hc]

#print axioms slack_lower_of_uniform_error
end DegreeLikelihood
open scoped BigOperators
open GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- A symmetric edge-probability array with zero diagonal has expected
Erdős–Gallai slack at least the missing mass on its induced pairs. -/
theorem expected_slack_of_pair_bound {n : ℕ} (p : Fin n → Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : ∀ i j, p i j = p j i) (hd : ∀ i, p i i = 0)
    (hp₀ : ∀ i j, 0 ≤ p i j) (hp₁ : ∀ i j, i ≠ j → p i j ≤ 1 - δ)
    (B : Finset (Fin n)) :
    δ * (B.card : ℝ) * ((B.card : ℝ) - 1) ≤
      slack (fun i => ∑ j, p i j) B := by
  classical
  have hb (j : Fin n) (hj : j ∈ Bᶜ) :
      (∑ i ∈ B, p j i) ≤ min (∑ i, p j i) (B.card : ℝ) := by
    refine le_min (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun i _ _ => hp₀ j i) ?_
    have hrow : (∑ i ∈ B, p j i) ≤ ∑ _i ∈ B, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hp₁ j i (fun he => (Finset.mem_compl.mp hj) (he.symm ▸ hi))).trans
        (sub_le_self 1 hδ)
    simpa using hrow
  have hcross := Finset.sum_le_sum (s := Bᶜ) (fun j hj => hb j hj)
  have heq : (∑ i ∈ B, ∑ j, p i j) =
      (∑ i ∈ B, ∑ j ∈ B, p i j) + ∑ j ∈ Bᶜ, ∑ i ∈ B, p j i := by
    calc
      _ = ∑ i ∈ B, ((∑ j ∈ B, p i j) + ∑ j ∈ Bᶜ, p i j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_add_sum_compl B (p i)).symm
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm (f := p)]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hs i j
  have hp (i : Fin n) (hi : i ∈ B) :
      (∑ j ∈ B, p i j) ≤ ((B.card : ℝ) - 1) * (1 - δ) := by
    have hc : ((B.erase i).card : ℝ) = (B.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one]
    have hz := Finset.sum_erase_add B (p i) hi
    rw [hd i, add_zero] at hz
    rw [← hz, ← hc]
    have h := Finset.sum_le_sum (s := B.erase i) (fun j hj =>
      hp₁ i j (Finset.mem_erase.mp hj).1.symm)
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have hinside := Finset.sum_le_sum (s := B) (fun i hi => hp i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hinside
  unfold slack
  nlinarith only [hcross, heq, hinside]

#print axioms expected_slack_of_pair_bound
end DegreeLikelihood

open GivenDegreeSeq.FixedPoint
namespace DegreeLikelihood

noncomputable def lowerProb (L : ℝ) : ℝ := Real.exp (-2*L) / (1 + Real.exp (-2*L))

theorem lowerProb_pos (L : ℝ) : 0 < lowerProb L := by
  unfold lowerProb
  positivity

theorem lowerProb_lt_one (L : ℝ) : lowerProb L < 1 := by
  unfold lowerProb
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem edgeProb_bounds {n : ℕ} (β : Fin n → ℝ) (L : ℝ) (hβ : ∀ i, |β i| ≤ L)
    (i j : Fin n) : lowerProb L ≤ edgeProb β i j ∧ edgeProb β i j ≤ 1 - lowerProb L := by
  have monotone : Monotone (fun x : ℝ => Real.exp x / (1+Real.exp x)) := by
    intro x y hxy
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [Real.exp_le_exp.mpr hxy]
  have hsumlo : -2*L ≤ β i + β j := by linarith [(abs_le.mp (hβ i)).1,(abs_le.mp (hβ j)).1]
  have hsumhi : β i + β j ≤ 2*L := by linarith [(abs_le.mp (hβ i)).2,(abs_le.mp (hβ j)).2]
  refine ⟨monotone hsumlo, (monotone hsumhi).trans ?_⟩
  change Real.exp (2*L)/(1+Real.exp (2*L)) ≤ 1 - lowerProb L
  suffices hh : Real.exp (2*L)/(1+Real.exp (2*L)) = 1-lowerProb L by rw [hh]
  unfold lowerProb
  rw [show -2*L = -(2*L) by ring, Real.exp_neg]
  have hp := Real.exp_pos (2*L)
  have h₁ : 1 + Real.exp (2*L) ≠ 0 := by positivity
  have h₂ : 1 + (Real.exp (2*L))⁻¹ ≠ 0 := by positivity
  field_simp [hp.ne', h₁, h₂] <;> ring

/-- The diagonal-zero array has row sums exactly the posted dbar. -/
theorem dbar_as_zero_diagonal_sum {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    dbar β i = ∑ j, if i = j then 0 else edgeProb β i j := by
  classical
  let f (j : Fin n) : ℝ := if i=j then 0 else edgeProb β i j
  have he := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hz : f i = 0 := by simp [f]
  rw [hz, add_zero] at he
  change dbar β i = ∑ j, f j
  rw [← he, dbar]
  apply Finset.sum_congr rfl
  intro j hj
  simp [f, (Finset.mem_erase.mp hj).1.symm]

theorem expected_beta_slack {n : ℕ} (β : Fin n → ℝ) (L : ℝ)
    (hβ : ∀ i, |β i| ≤ L) (B : Finset (Fin n)) :
    lowerProb L * (B.card : ℝ) * ((B.card : ℝ) - 1) ≤ slack (dbar β) B := by
  classical
  let p (i j : Fin n) : ℝ := if i=j then 0 else edgeProb β i j
  have hrow : (fun i => ∑ j, p i j) = dbar β := by
    funext i
    exact (dbar_as_zero_diagonal_sum β i).symm
  rw [← hrow]
  apply expected_slack_of_pair_bound p (lowerProb L) (lowerProb_pos L).le
  · intro i j
    by_cases h : i=j
    · simp [p,h]
    · simp [p,h,Ne.symm h,edgeProb,add_comm]
  · intro i
    simp [p]
  · intro i j
    by_cases hij : i=j
    · simp [p,hij]
    · simpa [p,hij] using (lowerProb_pos L).le.trans (edgeProb_bounds β L hβ i j).1
  · intro i j hij
    simpa [p,hij] using (edgeProb_bounds β L hβ i j).2

#print axioms edgeProb_bounds
#print axioms dbar_as_zero_diagonal_sum
#print axioms expected_beta_slack
end DegreeLikelihood

namespace DegreeLikelihood

/-- Keep the source's constants uniform in c: half the high-probability
error budget absorbs the missing one per inside vertex. -/
theorem finite_pair_loss (n b c δ x : ℝ)
    (hn : 0 ≤ n) (hb : 0 ≤ b) (hbn : b ≤ n) (hc : 0 ≤ c)
    (hcb : c*n ≤ b) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx : 2 ≤ x) :
    (δ * c^2) * n^2 - n*x ≤ δ*b*(b-1) - n*(x/2) := by
  have hsq : (c*n)^2 ≤ b^2 := pow_le_pow_left₀ (mul_nonneg hc hn) hcb 2
  have hsq' := mul_le_mul_of_nonneg_left hsq hδ
  have hdb := mul_le_mul_of_nonneg_right hδ1 hb
  have hx' := mul_le_mul_of_nonneg_left (show 1 ≤ x/2 by linarith) hn
  nlinarith only [hsq',hdb,hbn,hx']

theorem two_le_degree_radius {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Real.sqrt (6 * (n : ℝ) * Real.log (n : ℝ)) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : (1/2 : ℝ) ≤ Real.log (n : ℝ) :=
    (show (1/2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hn')
  have hp := mul_le_mul hn' hl (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith : 0 ≤ (n : ℝ))
  have hs : (2 : ℝ)^2 ≤ 6 * (n : ℝ) * Real.log (n : ℝ) := by nlinarith only [hp]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt hs

theorem observed_beta_slack {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (L c : ℝ) (hc : 0 ≤ c) (hβ : ∀ i, |β i| ≤ L)
    (d : Fin n → ℝ)
    (herr : ∀ i, |d i - dbar β i| ≤ Real.sqrt (6 * (n : ℝ) * Real.log n)/2)
    (B : Finset (Fin n)) (hB : c * (n : ℝ) ≤ (B.card : ℝ)) :
    (lowerProb L * c^2) * (n : ℝ)^2 -
        (n : ℝ) * Real.sqrt (6 * (n : ℝ) * Real.log n) ≤ slack d B := by
  have hcard : (B.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show B.card ≤ n by simpa using Finset.card_le_univ B)
  have h1 := finite_pair_loss (n : ℝ) (B.card : ℝ) c (lowerProb L)
    (Real.sqrt (6 * (n : ℝ) * Real.log n)) (by positivity) (by positivity) hcard hc hB
    (lowerProb_pos L).le (lowerProb_lt_one L).le (two_le_degree_radius hn)
  have h2 := expected_beta_slack β L hβ B
  have h3 := slack_lower_of_uniform_error (dbar β) d _ (by positivity) herr B
  linarith only [h1,h2,h3]

#print axioms finite_pair_loss
#print axioms observed_beta_slack
end DegreeLikelihood

open Filter MeasureTheory

namespace DegreeLikelihood

theorem degree_radius_eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ n : ℕ, C < (n : ℝ) →
      Real.sqrt (6 * (n : ℝ) * Real.log (n : ℝ)) ≤ δ * ((n : ℝ)-1) := by
  have heps : 0 < δ^2/24 := by positivity
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound heps)
  refine ⟨max 2 A, le_max_left _ _, ?_⟩
  intro n hn
  have hn₂ : (2 : ℝ) ≤ n := (le_max_left 2 A).trans hn.le
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  have hlog := hA (n : ℝ) ((le_max_right 2 A).trans hn.le)
  change |Real.log (n : ℝ)| ≤ δ^2/24 * |(n : ℝ)| at hlog
  rw [abs_of_nonneg hn₀] at hlog
  have hlu := (le_abs_self _).trans hlog
  have hsc := mul_le_mul_of_nonneg_left hlu (show 0 ≤ 6*(n : ℝ) by positivity)
  have hs : 6*(n : ℝ)*Real.log (n : ℝ) ≤ (δ*(n : ℝ)/2)^2 := by nlinarith only [hsc]
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (show 0 ≤ δ*(n : ℝ)/2 by positivity)] at hr
  have hz := mul_le_mul_of_nonneg_left
    (show (n : ℝ)/2 ≤ (n : ℝ)-1 by linarith) hδ.le
  linarith only [hr,hz]

theorem dbar_degree_margins {n : ℕ} (β : Fin n → ℝ) (L : ℝ)
    (hβ : ∀ i, |β i| ≤ L) (i : Fin n) :
    lowerProb L * ((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ (1-lowerProb L)*((n : ℝ)-1) := by
  have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by have := i.isLt; omega), Nat.cast_one]
  have hleft := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => (edgeProb_bounds β L hβ i j).1)
  have hright := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => (edgeProb_bounds β L hβ i j).2)
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hleft hright
  unfold dbar
  exact ⟨by linarith only [hleft], by linarith only [hright]⟩

/-- All of Lemma 4.2 except the uniform concentration estimate for its
explicit finite measure. The assumption is the sole probabilistic input. -/
theorem lemma_4_2_from_uniform_concentration
    (conc : ∀ n : ℕ, 2 ≤ n → ∀ β : Fin n → ℝ,
      ENNReal.ofReal (1 - 2 / (n : ℝ)^2) ≤
        betaModel β {G | ∀ i, |deg G i - dbar β i| ≤
          Real.sqrt (6 * (n : ℝ) * Real.log n)/2}) :
    ∀ L : ℝ, 0 ≤ L → ∃ C c₁ c₂ : ℝ, 0 < C ∧ c₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ c₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ c₃ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, C < (n : ℝ) → ∀ β : Fin n → ℝ, (∀ i, |β i| ≤ L) →
          ENNReal.ofReal (1 - 2 / (n : ℝ) ^ 2) ≤
            betaModel β {G | (∀ i, c₂ * ((n : ℝ) - 1) ≤ deg G i ∧ deg G i ≤ c₁ * ((n : ℝ) - 1)) ∧
              ∀ B : Finset (Fin n), c * (n : ℝ) ≤ (B.card : ℝ) →
                (c₃ - Real.sqrt (6 * Real.log n / n)) * (n : ℝ) ^ 2 ≤ slack (deg G) B} := by
  intro L hL
  let δ := lowerProb L
  have hδ₀ : 0 < δ := lowerProb_pos L
  have hδ₁ : δ < 1 := lowerProb_lt_one L
  obtain ⟨C,hC,hsmall⟩ := degree_radius_eventually_small hδ₀
  refine ⟨C,1-δ/2,δ/2,by linarith,⟨by linarith,by linarith⟩,⟨by positivity,by linarith⟩,?_⟩
  intro c hc
  have hc₂ : c^2 < 1 := by nlinarith only [hc.1,hc.2]
  refine ⟨δ*c^2,⟨mul_pos hδ₀ (pow_pos hc.1 _),(mul_lt_mul_of_pos_left hc₂ hδ₀).trans (by simpa using hδ₁)⟩,?_⟩
  intro n hn β hβ
  have hn₂ : (2 : ℝ) ≤ n := hC.trans hn.le
  have hn₂' : 2 ≤ n := by exact_mod_cast hn₂
  have hn₀ : (0 : ℝ) < n := by linarith
  have hsmall' := hsmall n hn
  apply (conc n hn₂' β).trans
  apply measure_mono
  intro G hG
  change (∀ i, |deg G i - dbar β i| ≤ Real.sqrt (6*(n : ℝ)*Real.log n)/2) at hG
  refine ⟨?_,?_⟩
  · intro i
    have hmean := dbar_degree_margins β L hβ i
    change δ*((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ (1-δ)*((n : ℝ)-1) at hmean
    have herr := abs_le.mp (hG i)
    constructor <;> nlinarith only [hmean.1,hmean.2,herr.1,herr.2,hsmall']
  · intro B hB
    have H := observed_beta_slack hn₂' β L c hc.1.le hβ (deg G) hG B hB
    have hfactor : Real.sqrt (6 * (n : ℝ) * Real.log n) =
        (n : ℝ) * Real.sqrt (6 * Real.log n / n) := by
      have he : 6*(n : ℝ)*Real.log n = (n : ℝ)^2*(6*Real.log n/n) := by
        field_simp [hn₀.ne']
        <;> ring
      rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn₀.le]
    rw [hfactor] at H
    change (δ*c^2 - Real.sqrt (6*Real.log n/n))*(n : ℝ)^2 ≤ slack (deg G) B
    change δ*c^2*(n : ℝ)^2 - (n : ℝ)*((n : ℝ)*Real.sqrt (6*Real.log n/n)) ≤ slack (deg G) B at H
    nlinarith only [H]

#print axioms degree_radius_eventually_small
#print axioms dbar_degree_margins
#print axioms lemma_4_2_from_uniform_concentration

end DegreeLikelihood

open scoped Topology
namespace DegreeLikelihood

/-- Bounded local preimages turn a point of the closure into an actual image.
Only compactness and continuity are needed for this part of the proof. -/
theorem mem_image_of_local_compact_preimages {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    {d : Y} (hd : d ∈ closure (Set.range f)) {U : Set Y} (hU : U ∈ 𝓝 d)
    (hpre : Set.range f ∩ U ⊆ f '' K) : d ∈ f '' K := by
  have hd' : d ∈ closure (Set.range f ∩ U) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨y,hy⟩ := mem_closure_iff_nhds.mp hd (V ∩ U) (Filter.inter_mem hV hU)
    exact ⟨y,hy.1.1,hy.2,hy.1.2⟩
  exact closure_minimal hpre (hK.image hf).isClosed hd'

theorem continuous_dbar (n : ℕ) :
    Continuous (fun β : Fin n → ℝ => dbar β) := by
  apply continuous_pi
  intro i
  simp only [dbar]
  apply continuous_finset_sum
  intro j _
  unfold edgeProb
  have he : Continuous (fun β : Fin n → ℝ => Real.exp (β i + β j)) :=
    Real.continuous_exp.comp ((continuous_apply i).add (continuous_apply j))
  exact he.div (continuous_const.add he) (fun β => by positivity)

theorem recover_MLEq_of_local_bounded_dbar {n : ℕ} (d : Fin n → ℝ) (M : ℝ)
    (hd : d ∈ closure (Set.range (fun β : Fin n → ℝ => dbar β)))
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 d)
    (hpre : ∀ y ∈ Set.range (fun β : Fin n → ℝ => dbar β) ∩ U,
      ∃ β : Fin n → ℝ, ‖β‖ ≤ M ∧ dbar β = y) :
    ∃ β : Fin n → ℝ, MLEq d β ∧ ‖β‖ ≤ M := by
  have hsub : Set.range (fun β : Fin n → ℝ => dbar β) ∩ U ⊆
      (fun β : Fin n → ℝ => dbar β) '' Metric.closedBall 0 M := by
    intro y hy
    obtain ⟨β,hβ,heq⟩ := hpre y hy
    exact ⟨β, Metric.mem_closedBall.mpr (by simpa using hβ),heq⟩
  obtain ⟨β,hβ,heq⟩ := mem_image_of_local_compact_preimages
    (continuous_dbar n) (isCompact_closedBall (0 : Fin n → ℝ) M) hd hU hsub
  refine ⟨β,?_ ,?_⟩
  · intro i
    exact (congrFun heq i).symm
  · simpa using Metric.mem_closedBall.mp hβ

#print axioms mem_image_of_local_compact_preimages
#print axioms recover_MLEq_of_local_bounded_dbar
end DegreeLikelihood

open scoped BigOperators
namespace DegreeLikelihood

noncomputable def logistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

theorem logistic_mono : Monotone logistic := by
  intro x y hxy
  unfold logistic
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [Real.exp_le_exp.mpr hxy]

theorem logistic_le_one (x : ℝ) : logistic x ≤ 1 := by
  unfold logistic
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp x)).mpr
  linarith

/-- An upper bound on the average logistic row weight forces a small coordinate. -/
theorem smaller_coordinate_of_upper_row {V : Type} (S : Finset V) (hne : S.Nonempty)
    (b c : ℝ) (β : V → ℝ)
    (hrow : (∑ j ∈ S, logistic (b + β j)) ≤ c * (S.card : ℝ))
    (hgap : c < logistic (b/2)) :
    ∃ j ∈ S, β j < -(b/2) := by
  by_contra! h
  have hsum : (∑ _j ∈ S, logistic (b/2)) ≤ ∑ j ∈ S, logistic (b + β j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact logistic_mono (by linarith [h j hj])
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hbad := mul_lt_mul_of_pos_left hgap hpos
  nlinarith only [hrow, hsum, hbad]

/-- A lower bound on the average logistic row weight forces a positive
fraction of large coordinates whenever the half-threshold row value is small. -/
theorem many_coordinates_of_lower_row {V : Type} (S : Finset V)
    (b c : ℝ) (hc : 0 ≤ c) (β : V → ℝ)
    [DecidablePred (fun j => -(b/2) ≤ β j)]
    (hrow : c * (S.card : ℝ) ≤ ∑ j ∈ S, logistic (b + β j))
    (hsmall : logistic (b/2) ≤ c/2) :
    (c/2) * (S.card : ℝ) ≤ ((S.filter (fun j => -(b/2) ≤ β j)).card : ℝ) := by
  let p (j : V) : Prop := -(b/2) ≤ β j
  have hsum : (∑ j ∈ S, logistic (b + β j)) ≤
      ∑ j ∈ S, (c/2 + if p j then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : p j
    · simp [hj]
      linarith [logistic_le_one (b + β j)]
    · simp only [if_neg hj, add_zero]
      exact (logistic_mono (by dsimp [p] at hj; linarith [lt_of_not_ge hj])).trans hsmall
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  change _ ≤ ((S.filter p).card : ℝ)
  nlinarith only [hsum,hrow]

#print axioms smaller_coordinate_of_upper_row
#print axioms many_coordinates_of_lower_row
end DegreeLikelihood
namespace DegreeLikelihood

theorem abs_log_ratio_le_of_floor (x y m : ℝ)
    (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log (x/y)| ≤ |x-y|/m := by
  have act (a b : ℝ) (ha : m ≤ a) (hb : m ≤ b) :
      Real.log (a/b) ≤ |a-b|/m := by
    have ha' := hm.trans_le ha
    have hb' := hm.trans_le hb
    calc
      Real.log (a/b) ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha' hb')
      _ = (a-b)/b := by field_simp [hb'.ne']
      _ ≤ |a-b|/b := div_le_div_of_nonneg_right (le_abs_self _) hb'.le
      _ ≤ |a-b|/m := div_le_div_of_nonneg_left (abs_nonneg _) hm hb
  have xp := hm.trans_le hx
  have yp := hm.trans_le hy
  have hxy := act x y hx hy
  have hyx := act y x hy hx
  rw [abs_sub_comm y x, Real.log_div yp.ne' xp.ne'] at hyx
  rw [Real.log_div xp.ne' yp.ne'] at hxy ⊢
  exact abs_le.mpr ⟨by linarith only [hyx],hxy⟩

/-- Turn the known first-step logarithmic ratio identity into an L∞ bound. -/
theorem first_step_norm_le_of_degree_floor {n : ℕ} (a b e d : Fin n → ℝ)
    (m ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε)
    (he : ∀ i, m ≤ e i) (hd : ∀ i, m ≤ d i)
    (herr : ∀ i, |e i - d i| ≤ ε)
    (hstep : ∀ i, a i - b i = Real.log (e i / d i)) :
    ‖a-b‖ ≤ ε/m := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |a i - b i| ≤ ε/m
  rw [hstep i]
  exact (abs_log_ratio_le_of_floor (e i) (d i) m hm (he i) (hd i)).trans
    (div_le_div_of_nonneg_right (herr i) hm.le)

#print axioms abs_log_ratio_le_of_floor
#print axioms first_step_norm_le_of_degree_floor
end DegreeLikelihood

open GivenDegreeSeq.FixedPoint GivenDegreeSeq.MLE
open scoped BigOperators
namespace DegreeLikelihood

theorem many_coordinates_of_lower_row_general {V : Type} (S : Finset V)
    (b c low : ℝ) (hlow : 0 ≤ low) (β : V → ℝ)
    [DecidablePred (fun j => -(b/2) ≤ β j)]
    (hrow : c * (S.card : ℝ) ≤ ∑ j ∈ S, logistic (b + β j))
    (hsmall : logistic (b/2) ≤ low) :
    (c-low) * (S.card : ℝ) ≤ ((S.filter (fun j => -(b/2) ≤ β j)).card : ℝ) := by
  let p (j : V) : Prop := -(b/2) ≤ β j
  have hsum : (∑ j ∈ S, logistic (b + β j)) ≤
      ∑ j ∈ S, (low + if p j then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : p j
    · simp [hj]
      linarith [logistic_le_one (b + β j)]
    · simp only [if_neg hj, add_zero]
      exact (logistic_mono (by dsimp [p] at hj; linarith [lt_of_not_ge hj])).trans hsmall
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  change _ ≤ ((S.filter p).card : ℝ)
  nlinarith only [hsum,hrow]

private theorem real_card_erase_triangle_free {n : ℕ} (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) = (n : ℝ)-1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by have := i.isLt; omega), Nat.cast_one]

/-- First large-coordinate step of the corrected paper proof with its
actual density c₂/2. Using c₂/4 for the small-probability term avoids a
loss of one vertex while keeping the same final constants. -/
theorem high_parameter_forces_dense_high_set {n : ℕ} (hn : 3 ≤ n)
    (β : Fin n → ℝ) (i : Fin n) (c₁ c₂ : ℝ) (hc₂ : 0 ≤ c₂)
    (hupper : dbar β i ≤ c₁*((n : ℝ)-1))
    (hlower : ∀ j, c₂*((n : ℝ)-1) ≤ dbar β j)
    (hlarge : c₁ < logistic (β i/2))
    (hsmall : logistic (-β i/4) ≤ c₂/4) :
    (c₂/2)*(n : ℝ) ≤ ((Finset.univ.filter (fun k : Fin n => β i/4 ≤ β k)).card : ℝ) := by
  classical
  have hup : (∑ j ∈ Finset.univ.erase i, logistic (β i+β j)) ≤
      c₁*((Finset.univ.erase i).card : ℝ) := by
    rw [real_card_erase_triangle_free]
    exact hupper
  have hnonempty : (Finset.univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j,_,hj⟩ := smaller_coordinate_of_upper_row (Finset.univ.erase i)
    hnonempty (β i) c₁ β hup hlarge
  have hlo : c₂*((Finset.univ.erase j).card : ℝ) ≤
      ∑ k ∈ Finset.univ.erase j, logistic (β j+β k) := by
    rw [real_card_erase_triangle_free]
    exact hlower j
  have hsmall' : logistic (β j/2) ≤ c₂/4 := (logistic_mono (by linarith)).trans hsmall
  have hcount := many_coordinates_of_lower_row_general
    (Finset.univ.erase j) (β j) c₂ (c₂/4) (by positivity) β hlo hsmall'
  rw [real_card_erase_triangle_free] at hcount
  have hsub : ((Finset.univ.erase j).filter (fun k => -(β j/2) ≤ β k)) ⊆
      Finset.univ.filter (fun k : Fin n => β i/4 ≤ β k) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by linarith [(Finset.mem_filter.mp hk).2]⟩
  have hcard := Finset.card_le_card hsub
  have hcard' : ((((Finset.univ.erase j).filter (fun k => -(β j/2) ≤ β k)).card : ℝ)) ≤
      ((Finset.univ.filter (fun k : Fin n => β i/4 ≤ β k)).card : ℝ) := by exact_mod_cast hcard
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have H := mul_nonneg hc₂ (show 0 ≤ (n : ℝ)-3 by linarith)
  nlinarith only [hcount,hcard',H]

#print axioms high_parameter_forces_dense_high_set
end DegreeLikelihood

namespace DegreeLikelihood

/-- After the degree floor δ(n−1)/2, the half-radius event gives the
first-step scale in Theorem 1.3, uniform in n. -/
theorem first_step_scale {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (Real.sqrt (6*(n : ℝ)*Real.log n)/2) / (δ*((n : ℝ)-1)/2) ≤
      (6/δ) * Real.sqrt (Real.log n/n) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hm : 0 < δ*((n : ℝ)-1)/2 := by
    exact div_pos (mul_pos hδ (by linarith)) (by norm_num)
  let A := Real.sqrt (Real.log n/n)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hrad : Real.sqrt (6*(n : ℝ)*Real.log n) = (n : ℝ)*(Real.sqrt 6*A) := by
    have he : 6*(n : ℝ)*Real.log n = (n : ℝ)^2*(6*(Real.log n/n)) := by
      field_simp [hn₀.ne']
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn₀.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  have hs : Real.sqrt 6 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    apply Real.sqrt_le_sqrt
    norm_num
  have hz : (n : ℝ)*(Real.sqrt 6*A) ≤ (2*((n : ℝ)-1))*(3*A) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hs hA)
      (mul_nonneg (Real.sqrt_nonneg _) hA) (by linarith)
  apply (div_le_iff₀ hm).mpr
  rw [hrad]
  calc
    (n : ℝ)*(Real.sqrt 6*A)/2 ≤ (2*((n : ℝ)-1))*(3*A)/2 :=
      div_le_div_of_nonneg_right hz (by norm_num)
    _ = (6/δ)*A*(δ*((n : ℝ)-1)/2) := by
      field_simp [hδ.ne']
      <;> ring

#print axioms first_step_scale
end DegreeLikelihood

namespace DegreeLikelihood

/-- A slightly weaker positive coefficient can be chosen without changing
which natural cardinalities satisfy the threshold. This permits perturbing
degree vectors inside a neighborhood in the source Lemma 4.1. -/
theorem thin_threshold_stable (n c : ℝ) (hn : 0 < n) (hc : 0 < c) :
    ∃ c' : ℝ, c/2 ≤ c' ∧ c' < c ∧
      ∀ b : ℕ, c'/2*n ≤ (b : ℝ) → c/2*n ≤ (b : ℝ) := by
  let a := c/2*n
  let k : ℤ := ⌈a⌉
  have ha : 0 < a := by dsimp [a]; positivity
  have hk : ((k-1 : ℤ) : ℝ) < a := by
    exact Int.lt_ceil.mp (by dsimp [k]; omega)
  let t := (max (a/2) ((k-1 : ℤ) : ℝ) + a)/2
  have htlo : a/2 < t := by
    dsimp [t]
    linarith [le_max_left (a/2) ((k-1 : ℤ) : ℝ)]
  have htk : ((k-1 : ℤ) : ℝ) < t := by
    dsimp [t]
    linarith [le_max_right (a/2) ((k-1 : ℤ) : ℝ)]
  have hthi : t < a := by
    dsimp [t]
    linarith [max_lt (by linarith : a/2 < a) hk]
  let c' := 2*t/n
  have hceq : c'/2*n = t := by
    dsimp [c']
    field_simp [hn.ne']
    <;> ring
  refine ⟨c', ?_, ?_, ?_⟩
  · have H : (c/2)/2*n ≤ c'/2*n := by
      rw [hceq]
      dsimp [a] at htlo
      linarith
    have H' := (mul_le_mul_iff_left₀ hn).mp H
    linarith
  · have H : c'/2*n < c/2*n := by
      rw [hceq]
      exact hthi
    have H' := (mul_lt_mul_iff_left₀ hn).mp H
    linarith
  · intro b hb
    rw [hceq] at hb
    have hkb : k ≤ (b : ℤ) := by
      by_contra hnkb
      have hh : (b : ℤ) ≤ k-1 := by omega
      have hh' : (b : ℝ) ≤ ((k-1 : ℤ) : ℝ) := by exact_mod_cast hh
      linarith only [hb,htk,hh']
    exact_mod_cast (Int.ceil_le.mp hkb)

#print axioms thin_threshold_stable
end DegreeLikelihood

open scoped Topology
namespace DegreeLikelihood

/-- At fixed n the original paper's strict margins persist with slightly
relaxed constants. The flexible lower coefficient stays in the compact
interval [c₂/2,c₂], and does not change the required test subsets. -/
theorem source_slack_neighborhood {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℝ)
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ < 1) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hdeg : ∀ i, c₂*((n : ℝ)-1) ≤ d i ∧ d i ≤ c₁*((n : ℝ)-1))
    (hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
      c₃*(n : ℝ)^2 ≤ slack d B) :
    ∃ c₁' c₂' : ℝ, c₁' = (c₁+1)/2 ∧ c₁ < c₁' ∧ c₁' < 1 ∧ c₂/2 ≤ c₂' ∧ c₂' < c₂ ∧
      ∃ U : Set (Fin n → ℝ), U ∈ 𝓝 d ∧ ∀ y ∈ U,
        (∀ i, c₂'*((n : ℝ)-1) ≤ y i ∧ y i ≤ c₁'*((n : ℝ)-1)) ∧
        ∀ B : Finset (Fin n), c₂'/2*(n : ℝ) ≤ (B.card : ℝ) →
          (c₃/2)*(n : ℝ)^2 ≤ slack y B := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hn₁ : (0 : ℝ) < (n : ℝ)-1 := by linarith
  obtain ⟨c₂',hc₂lo,hc₂hi,hstable⟩ := thin_threshold_stable (n : ℝ) c₂ hn₀ hc₂
  let c₁' := (c₁+1)/2
  have hc₁lo : c₁ < c₁' := by dsimp [c₁']; linarith
  have hc₁hi : c₁' < 1 := by dsimp [c₁']; linarith
  let ε₁ := (c₁'-c₁)*((n : ℝ)-1)
  let ε₂ := (c₂-c₂')*((n : ℝ)-1)
  let ε₃ := (c₃/2)*(n : ℝ)
  let ε := min ε₁ (min ε₂ ε₃)
  have he : 0 < ε := by
    refine lt_min (mul_pos (sub_pos.mpr hc₁lo) hn₁) (lt_min ?_ ?_)
    · exact mul_pos (sub_pos.mpr hc₂hi) hn₁
    · exact mul_pos (by positivity : 0 < c₃/2) hn₀
  have he₁ : ε ≤ ε₁ := min_le_left _ _
  have he₂ : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁',c₂',rfl,hc₁lo,hc₁hi,hc₂lo,hc₂hi,Metric.ball d ε,Metric.ball_mem_nhds d he,?_⟩
  intro y hy
  have hnorm : ‖y-d‖ ≤ ε := (show ‖y-d‖ < ε by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hy).le
  have herr (i : Fin n) : |y i-d i| ≤ ε := by
    have H := (norm_le_pi_norm (y-d) i).trans hnorm
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using H
  refine ⟨?_,?_⟩
  · intro i
    have H := abs_le.mp (herr i)
    dsimp [ε₁] at he₁
    dsimp [ε₂] at he₂
    exact ⟨by linarith only [H.1,he₂,(hdeg i).1],
      by linarith only [H.2,he₁,(hdeg i).2]⟩
  · intro B hB
    have H := slack_lower_of_uniform_error d y ε he.le herr B
    have hD := hslack B (hstable B.card hB)
    have hmul := mul_le_mul_of_nonneg_left he₃ hn₀.le
    dsimp [ε₃] at hmul
    nlinarith only [H,hD,hmul]

#print axioms source_slack_neighborhood
end DegreeLikelihood

namespace DegreeLikelihood

/-- Elementary tail bound sufficient to select finite uniform constants;
no exponential asymptotics or floating-point approximations are needed. -/
theorem logistic_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    logistic (-x) ≤ 1/(1+x) := by
  calc
    logistic (-x) ≤ Real.exp (-x) := by
      unfold logistic
      apply (div_le_iff₀ (by positivity)).mpr
      have h := sq_nonneg (Real.exp (-x))
      nlinarith only [h]
    _ = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    _ ≤ 1/(1+x) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

theorem one_sub_logistic (x : ℝ) : 1 - logistic x = logistic (-x) := by
  unfold logistic
  rw [Real.exp_neg]
  have hp := Real.exp_pos x
  have h₁ : 1 + Real.exp x ≠ 0 := by positivity
  have h₂ : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [hp.ne', h₁, h₂] <;> ring

/-- Pick x at least 1/r to make both logistic tails strictly smaller than r. -/
theorem logistic_tails_lt_of_inv_le {x r : ℝ} (hr : 0 < r) (hx : 1/r ≤ x) :
    logistic (-x) < r ∧ 1-r < logistic x := by
  have hx₀ : 0 ≤ x := (div_pos zero_lt_one hr).le.trans hx
  have hs : logistic (-x) < r := by
    refine (logistic_neg_le_inv_one_add hx₀).trans_lt ?_
    apply (div_lt_iff₀ (by linarith)).mpr
    have H := (div_le_iff₀ hr).mp hx
    nlinarith only [H,hr]
  exact ⟨hs, by rw [← one_sub_logistic] at hs; linarith⟩

#print axioms logistic_tails_lt_of_inv_le
end DegreeLikelihood

namespace DegreeLikelihood

/-- After controlling the largest beta parameter, the lower degree margin
gives a lower bound for every beta coordinate. -/
theorem beta_lower_bound_from_upper {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (U c : ℝ) (hc : 0 < c) (hu : ∀ j, β j ≤ U)
    (hdeg : ∀ i, c*((n : ℝ)-1) ≤ dbar β i) (i : Fin n) :
    -U-1/c ≤ β i := by
  by_contra! h
  have Hx : 1/c ≤ -(β i + U) := by linarith
  have hsmall := (logistic_tails_lt_of_inv_le hc Hx).1
  have hsmall' : logistic (β i+U) < c := by simpa using hsmall
  have hsum : dbar β i ≤ ∑ _j ∈ Finset.univ.erase i, logistic (β i+U) := by
    unfold dbar
    apply Finset.sum_le_sum
    intro j _
    exact logistic_mono (by linarith [hu j])
  simp only [Finset.sum_const, nsmul_eq_mul, real_card_erase_triangle_free] at hsum
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbad := mul_lt_mul_of_pos_left hsmall' (show 0 < (n : ℝ)-1 by linarith)
  nlinarith only [hsum,hbad,hdeg i]

#print axioms beta_lower_bound_from_upper
end DegreeLikelihood

namespace DegreeLikelihood

/-- An explicit locally bounded threshold for the repaired finite-n argument.
The last term dominates the range occupied by all the disjoint strips. -/
noncomputable def repairedBetaUpper (c₁ c₂ c₃ : ℝ) : ℝ :=
  1 + 4/(1-c₁) + 16/c₂ + 32/c₃ + 256*(4/c₃+1)/c₃

theorem repaired_upper_dominates (c₁ c₂ c₃ M : ℝ)
    (hc₁ : c₁ < 1) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hM : repairedBetaUpper c₁ c₂ c₃ ≤ M) :
    1/(1-c₁) ≤ M/2 ∧ 4/c₂ ≤ M/4 ∧ 4/c₃ ≤ M/8 ∧
      16*(⌈4/c₃⌉₊ : ℝ)*(16/c₃) ≤ M := by
  have H1 : 0 < (4 : ℝ)/(1-c₁) := div_pos (by norm_num) (sub_pos.mpr hc₁)
  have H2 : 0 < (16 : ℝ)/c₂ := by positivity
  have H3 : 0 < (32 : ℝ)/c₃ := by positivity
  have H4 : 0 < (256 : ℝ)*(4/c₃+1)/c₃ := by positivity
  have hK := (Nat.ceil_lt_add_one (show 0 ≤ (4 : ℝ)/c₃ by positivity)).le
  have hk := mul_le_mul_of_nonneg_right hK (show 0 ≤ (256 : ℝ)/c₃ by positivity)
  unfold repairedBetaUpper at hM
  have E1 : 4/(1-c₁) = 4*(1/(1-c₁)) := by ring
  have E2 : 16/c₂ = 4*(4/c₂) := by ring
  have E3 : 32/c₃ = 8*(4/c₃) := by ring
  rw [E1] at H1
  rw [E2] at H2
  rw [E3] at H3
  rw [E1,E2,E3] at hM
  refine ⟨?_,?_,?_,?_⟩
  · have H0 : 0 < (1 : ℝ)/(1-c₁) := div_pos one_pos (sub_pos.mpr hc₁)
    nlinarith only [H0,H2,H3,H4,hM]
  · nlinarith only [H1,H3,H4,hM]
  · nlinarith only [H1,H2,H4,hM]
  · calc
      16*(⌈4/c₃⌉₊ : ℝ)*(16/c₃) = (⌈4/c₃⌉₊ : ℝ)*(256/c₃) := by ring
      _ ≤ (4/c₃+1)*(256/c₃) := hk
      _ = 256*(4/c₃+1)/c₃ := by ring
      _ ≤ M := by linarith only [hM,H1,H2,H3]

theorem repaired_upper_bounded_on_compact {K : Set (ℝ×ℝ×ℝ)} (hK : IsCompact K)
    (hdom : K ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) :
    BddAbove ((fun p : ℝ×ℝ×ℝ => repairedBetaUpper p.1 p.2.1 p.2.2 + 1/p.2.1) '' K) := by
  apply (hK.image_of_continuousOn ?_).bddAbove
  intro p hp
  have hp' := hdom hp
  have h1 : 1 - p.1 ≠ 0 := (sub_pos.mpr hp'.1.2).ne'
  have h2 : p.2.1 ≠ 0 := hp'.2.1.1.ne'
  have h3 : p.2.2 ≠ 0 := hp'.2.2.ne'
  apply ContinuousAt.continuousWithinAt
  unfold repairedBetaUpper
  fun_prop (disch := assumption)

#print axioms repaired_upper_dominates
#print axioms repaired_upper_bounded_on_compact
end DegreeLikelihood

namespace DegreeLikelihood

/-- Fixed, locally bounded source constants for the compact-preimage step.
The only assumption is the uniform bound on parameters that already realize
their degree vectors, not existence of an MLE for boundary vectors. -/
theorem source_MLEq_from_bounded_realizations
    (bounded : ∀ c₁ c₂ c₃ : ℝ, c₁ ∈ Set.Ioo (0 : ℝ) 1 → c₂ ∈ Set.Ioo (0 : ℝ) 1 → 0 < c₃ →
      ∀ {n : ℕ}, 3 ≤ n → ∀ β : Fin n → ℝ,
        (∀ i, c₂*((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ c₁*((n : ℝ)-1)) →
        (∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
          c₃*(n : ℝ)^2 ≤ slack (dbar β) B) →
        ‖β‖ ≤ repairedBetaUpper c₁ c₂ c₃ + 1/c₂)
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₃ : 0 < c₃) {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℝ)
    (hd : d ∈ closure (Set.range (fun β : Fin n → ℝ => dbar β)))
    (hdeg : ∀ i, c₂*((n : ℝ)-1) ≤ d i ∧ d i ≤ c₁*((n : ℝ)-1))
    (hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
      c₃*(n : ℝ)^2 ≤ slack d B) :
    ∃ β : Fin n → ℝ, MLEq d β ∧
      ‖β‖ ≤ repairedBetaUpper ((c₁+1)/2) (c₂/2) (c₃/2) + 1/(c₂/2) := by
  obtain ⟨u,v,hu,hulo,huhi,hvlo,hvhi,W,hW,hgood⟩ :=
    source_slack_neighborhood (by omega : 2 ≤ n) d c₁ c₂ c₃ hc₁.2 hc₂.1 hc₃ hdeg hslack
  apply recover_MLEq_of_local_bounded_dbar d _ hd hW
  intro y hy
  obtain ⟨β,rfl⟩ := hy.1
  obtain ⟨hdeg',hslack'⟩ := hgood _ hy.2
  have hc₂lo : (0 : ℝ) < c₂/2 := by linarith [hc₂.1]
  have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc₂lo.trans_le hvlo,hvhi.trans hc₂.2⟩
  have H := bounded u v (c₃/2) ⟨hc₁.1.trans hulo,huhi⟩ hv (by positivity)
    hn β hdeg' hslack'
  have H16 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) hc₂lo hvlo
  have H1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hc₂lo hvlo
  refine ⟨β,H.trans ?_,rfl⟩
  rw [hu]
  unfold repairedBetaUpper
  linarith only [H16,H1]

#print axioms source_MLEq_from_bounded_realizations
end DegreeLikelihood

namespace DegreeLikelihood

/-- The cut corresponding to the midpoint of a strip of scores. -/
noncomputable def cutLevel (a r w : ℝ) : ℝ := -a - (r+1/2)*w

theorem beta_cut_threshold_bounds (M w : ℝ) {K : ℕ} (r : Fin K)
    (hw : 0 ≤ w) (hM : 16*(K : ℝ)*w ≤ M) :
    M/16 ≤ cutLevel (-M/8) (r.val : ℝ) w ∧
      cutLevel (-M/8) (r.val : ℝ) w ≤ M/4 := by
  have hr₀ : (0 : ℝ) ≤ (r.val : ℝ) := by positivity
  have hr : r.val + 1 ≤ K := r.isLt
  have hr' : (r.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hr
  have hprod := mul_le_mul_of_nonneg_right
    (show (r.val : ℝ)+1/2 ≤ K by linarith) hw
  have hp : 0 ≤ ((r.val : ℝ)+1/2)*w := by positivity
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ 16*(K : ℝ)*w).trans hM
  unfold cutLevel
  constructor <;> linarith only [hprod,hp,hM,hM₀]

theorem cut_high_cross (a r w x y : ℝ)
    (hx : cutLevel a r w ≤ x) (hy : a+(r+1)*w ≤ y) : w/2 ≤ x+y := by
  unfold cutLevel at hx
  linarith only [hx,hy]

theorem cut_low_exterior (a r w x y : ℝ)
    (hx : x ≤ cutLevel a r w) (hy : y ≤ a+r*w) : x+y ≤ -w/2 := by
  unfold cutLevel at hx
  linarith only [hx,hy]

theorem logistic_deficit_of_score (x r : ℝ) (hr : 0 < r) (hx : 1/r ≤ x) :
    1-logistic x ≤ r := by
  simpa only [one_sub_logistic] using (logistic_tails_lt_of_inv_le hr hx).1.le

theorem logistic_mass_of_low_score (x r : ℝ) (hr : 0 < r) (hx : x ≤ -(1/r)) :
    logistic x ≤ r := by
  have htail := (logistic_tails_lt_of_inv_le hr
    (show 1/r ≤ -x by linarith)).1
  simpa using htail.le

#print axioms beta_cut_threshold_bounds
#print axioms cut_high_cross
#print axioms cut_low_exterior
#print axioms logistic_deficit_of_score
end DegreeLikelihood

namespace DegreeLikelihood

/-- Only the upper coordinate bound needs the strip argument. This closes
the sup-norm estimate once that upper bound is available. -/
theorem beta_norm_of_upper_coordinate_bound {n : ℕ} (hn : 2 ≤ n) (β : Fin n → ℝ)
    (U c : ℝ) (hU : 0 ≤ U) (hc : 0 < c)
    (hu : ∀ i, β i ≤ U) (hd : ∀ i, c*((n : ℝ)-1) ≤ dbar β i) :
    ‖β‖ ≤ U+1/c := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |β i| ≤ U+1/c
  apply abs_le.mpr
  have H := beta_lower_bound_from_upper hn β U c hc hu hd i
  exact ⟨by linarith only [H],(hu i).trans (le_add_of_nonneg_right (by positivity))⟩

#print axioms beta_norm_of_upper_coordinate_bound

end DegreeLikelihood

namespace DegreeLikelihood

/-- Abstract thin-strip counting input; cardinal multiplication is in Nat. -/
def ThinStripInput : Prop :=
  ∀ {V : Type} (S : Finset V) (β : V → ℝ) (a w : ℝ) (K : ℕ),
    0 < w → 0 < K →
    ∃ r : Fin K, K * (S.filter
      (fun i => a+(r.val : ℝ)*w ≤ β i ∧ β i < a+((r.val : ℝ)+1)*w)).card ≤ S.card

/-- Abstract finite row-sum bound for the three possible exterior types. -/
def SlackUpperInput : Prop :=
  ∀ {n : ℕ} (p : Fin n → Fin n → ℝ) (B D : Finset (Fin n)) (u v : ℝ),
    0 ≤ u → 0 ≤ v →
    (∀ i j, p i j = p j i) → (∀ i, p i i = 0) →
    (∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) →
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1-u ≤ p i j) →
    (∀ j ∈ Bᶜ, (∀ i ∈ B, 1-v ≤ p j i) ∨
      (∀ i ∈ Bᶜ, i ≠ j → p j i ≤ v) ∨ j ∈ D) →
    slack (fun i => ∑ j, p i j) B ≤ u*(n : ℝ)^2 + 2*v*(n : ℝ)^2 + (D.card : ℝ)*n

/-- Quantitative realization bound for the source cutoff c₂/2,
factored over the two remaining finite combinatorial inputs. -/
theorem source_realization_bounded_from_finite_inputs
    (strip : ThinStripInput) (upper : SlackUpperInput)
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₃ : 0 < c₃) {n : ℕ} (hn : 3 ≤ n) (β : Fin n → ℝ)
    (hdeg : ∀ i, c₂*((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ c₁*((n : ℝ)-1))
    (hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
      c₃*(n : ℝ)^2 ≤ slack (dbar β) B) :
    ‖β‖ ≤ repairedBetaUpper c₁ c₂ c₃+1/c₂ := by
  classical
  have U₀ : 0 ≤ repairedBetaUpper c₁ c₂ c₃ := by
    unfold repairedBetaUpper
    have H1 : 0 < 1-c₁ := sub_pos.mpr hc₁.2
    have H2 : 0 < c₂ := hc₂.1
    positivity
  apply beta_norm_of_upper_coordinate_bound (by omega : 2 ≤ n) β _ c₂ U₀ hc₂.1
    ?_ (fun i => (hdeg i).1)
  intro k
  by_contra! hbig
  let M := β k
  let w := 16/c₃
  let K := ⌈4/c₃⌉₊
  let a := -M/8
  have hdom := repaired_upper_dominates c₁ c₂ c₃ M hc₁.2 hc₂.1 hc₃ hbig.le
  have hhigh : c₁ < logistic (β k/2) := by
    have H := (logistic_tails_lt_of_inv_le (sub_pos.mpr hc₁.2) hdom.1).2
    change 1-(1-c₁) < logistic (β k/2) at H
    linarith only [H]
  have hsmall : logistic (-β k/4) ≤ c₂/4 := by
    apply logistic_mass_of_low_score _ _ (by have := hc₂.1; positivity)
    have H : 1/(c₂/4) = 4/c₂ := by ring
    rw [H]
    have Hd : 4/c₂ ≤ β k/4 := hdom.2.1
    linarith only [Hd]
  have hset := high_parameter_forces_dense_high_set hn β k c₁ c₂ hc₂.1.le
    (hdeg k).2 (fun i => (hdeg i).1) hhigh hsmall
  have hw : 0 < w := by dsimp [w]; positivity
  have hK₀ : (4/c₃ : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK : 0 < K := by
    have hpos : (0 : ℝ) < 4/c₃ := by positivity
    exact_mod_cast hpos.trans_le hK₀
  obtain ⟨r,hr⟩ := strip Finset.univ β a w K hw hK
  let D := Finset.univ.filter (fun i : Fin n =>
    a+(r.val : ℝ)*w ≤ β i ∧ β i < a+((r.val : ℝ)+1)*w)
  let T := cutLevel a (r.val : ℝ) w
  let B := Finset.univ.filter (fun i : Fin n => T ≤ β i)
  have hT : M/16 ≤ T ∧ T ≤ M/4 := beta_cut_threshold_bounds M w r hw.le hdom.2.2.2
  have hwitness : c₂/2*(n : ℝ) ≤ (B.card : ℝ) := by
    apply hset.trans
    exact_mod_cast Finset.card_le_card (show (Finset.univ.filter (fun j : Fin n => β k/4 ≤ β j)) ⊆ B from by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2.trans (Finset.mem_filter.mp hj).2⟩)
  have hcK : 1 ≤ (c₃/4)*(K : ℝ) := by
    have H := (div_le_iff₀ hc₃).mp hK₀
    nlinarith only [H]
  have hD : (K : ℝ)*(D.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show K*D.card ≤ n by simpa using hr)
  have hstrip : (D.card : ℝ) ≤ (c₃/4)*(n : ℝ) := by
    have H1 := mul_le_mul_of_nonneg_right hcK (show (0 : ℝ) ≤ D.card by positivity)
    have H2 := mul_le_mul_of_nonneg_left hD (show 0 ≤ c₃/4 by positivity)
    nlinarith only [H1,H2]
  let p (i j : Fin n) : ℝ := if i=j then 0 else edgeProb β i j
  have xp : ∀ x : ℝ, 0 ≤ logistic x := fun x => div_nonneg (Real.exp_pos _).le (by positivity)
  have hsym (i j : Fin n) : p i j = p j i := by
    by_cases h : i=j
    · simp [p,h]
    · simp [p,h,Ne.symm h,edgeProb,add_comm]
  have hdiag (i : Fin n) : p i i = 0 := by simp [p]
  have hunit (i j : Fin n) : 0 ≤ p i j ∧ p i j ≤ 1 := by
    by_cases h : i=j
    · simp [p,h]
    · exact ⟨by simpa [p,h,edgeProb,logistic] using xp (β i+β j),
        by simpa [p,h,edgeProb,logistic] using logistic_le_one (β i+β j)⟩
  have hint (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) (hij : i ≠ j) :
      1-c₃/4 ≤ p i j := by
    have ha := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    have hx : 1/(c₃/4) ≤ β i+β j := by
      rw [show 1/(c₃/4) = 4/c₃ by ring]
      linarith only [ha,hb,hT.1,hdom.2.2.1]
    have H := logistic_deficit_of_score _ _ (by positivity : 0 < c₃/4) hx
    have hp : p i j = logistic (β i+β j) := by simp [p,hij,edgeProb,logistic]
    rw [hp]
    linarith only [H]
  have hext (j : Fin n) (hj : j ∈ Bᶜ) :
      (∀ i ∈ B, 1-c₃/8 ≤ p j i) ∨
      (∀ i ∈ Bᶜ, i ≠ j → p j i ≤ c₃/8) ∨ j ∈ D := by
    by_cases hh : a+((r.val : ℝ)+1)*w ≤ β j
    · left
      intro i hi
      have hij : j ≠ i := fun e => (Finset.mem_compl.mp hj) (e.symm ▸ hi)
      have hx := cut_high_cross a (r.val : ℝ) w (β i) (β j) (Finset.mem_filter.mp hi).2 hh
      have he : w/2 = 1/(c₃/8) := by dsimp [w]; ring
      rw [he] at hx
      have H := logistic_deficit_of_score _ _ (by positivity : 0 < c₃/8) hx
      have hp : p j i = logistic (β i+β j) := by simp [p,hij,edgeProb,logistic,add_comm]
      rw [hp]
      linarith only [H]
    · by_cases hl : β j ≤ a+(r.val : ℝ)*w
      · right
        left
        intro i hi hij
        have hni : ¬ i ∈ B := Finset.mem_compl.mp hi
        have hx : β i ≤ T := by
          by_contra! hx
          exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.le⟩)
        have hs := cut_low_exterior a (r.val : ℝ) w (β i) (β j) hx hl
        have he : -w/2 = -(1/(c₃/8)) := by dsimp [w]; ring
        rw [he] at hs
        have H := logistic_mass_of_low_score _ _ (by positivity : 0 < c₃/8) hs
        simpa [p,hij.symm,edgeProb,logistic,add_comm] using H
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(lt_of_not_ge hl).le,lt_of_not_ge hh⟩))
  have hupper := upper p B D (c₃/4) (c₃/8) (by positivity) (by positivity)
    hsym hdiag hunit hint hext
  have hrow : (fun i => ∑ j, p i j) = dbar β := by
    funext i
    exact (dbar_as_zero_diagonal_sum β i).symm
  rw [hrow] at hupper
  have hmul := mul_le_mul_of_nonneg_right hstrip (show (0 : ℝ) ≤ n by positivity)
  have hlow := hslack B hwitness
  have hpos : 0 < c₃*(n : ℝ)^2 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  nlinarith only [hupper,hlow,hmul,hpos]

#print axioms source_realization_bounded_from_finite_inputs
end DegreeLikelihood

namespace DegreeLikelihood

noncomputable def repairedMLEBound (c₁ c₂ c₃ : ℝ) : ℝ :=
  repairedBetaUpper ((c₁+1)/2) (c₂/2) (c₃/2) + 1/(c₂/2)

theorem repaired_MLE_bound_bounded_on_compact {K : Set (ℝ×ℝ×ℝ)} (hK : IsCompact K)
    (hdom : K ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) :
    BddAbove ((fun p : ℝ×ℝ×ℝ => repairedMLEBound p.1 p.2.1 p.2.2) '' K) := by
  apply (hK.image_of_continuousOn ?_).bddAbove
  intro p hp
  have hp' := hdom hp
  have h1 : 1 - (p.1+1)/2 ≠ 0 := by
    have H := hp'.1.2
    exact (show 0 < 1-(p.1+1)/2 by linarith).ne'
  have h2 : p.2.1/2 ≠ 0 := (div_pos hp'.2.1.1 (by norm_num)).ne'
  have h3 : p.2.2/2 ≠ 0 := (div_pos hp'.2.2 (by norm_num)).ne'
  apply ContinuousAt.continuousWithinAt
  unfold repairedMLEBound repairedBetaUpper
  fun_prop (disch := assumption)

/-- Corrected source threshold, for n≥3 and the closure of the row-sum
range, modulo only the named finite-strip and finite-slack algebra inputs. -/
theorem source_MLEq_repaired_from_finite_inputs
    (strip : ThinStripInput) (upper : SlackUpperInput)
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₃ : 0 < c₃) {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℝ)
    (hd : d ∈ closure (Set.range (fun β : Fin n → ℝ => dbar β)))
    (hdeg : ∀ i, c₂*((n : ℝ)-1) ≤ d i ∧ d i ≤ c₁*((n : ℝ)-1))
    (hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
      c₃*(n : ℝ)^2 ≤ slack d B) :
    ∃ β : Fin n → ℝ, MLEq d β ∧ ‖β‖ ≤ repairedMLEBound c₁ c₂ c₃ := by
  exact source_MLEq_from_bounded_realizations
    (source_realization_bounded_from_finite_inputs strip upper)
    c₁ c₂ c₃ hc₁ hc₂ hc₃ hn d hd hdeg hslack

#print axioms repaired_MLE_bound_bounded_on_compact
#print axioms source_MLEq_repaired_from_finite_inputs
end DegreeLikelihood
open scoped BigOperators
open GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- Finite deterministic split bound. High and low need not be disjoint;
every exterior vertex outside the strip must be one or the other. -/
theorem split_slack_upper {n : ℕ} (p : Fin n → Fin n → ℝ)
    (B H L S : Finset (Fin n)) (u v : ℝ) (m : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : ∀ i j, p i j = p j i) (hd : ∀ i, p i i = 0)
    (hp₀ : ∀ i j, 0 ≤ p i j) (hp₁ : ∀ i j, p i j ≤ 1)
    (hcover : ∀ j ∈ Bᶜ, j ∈ H ∨ j ∈ L ∨ j ∈ S)
    (hinside : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 - u ≤ p i j)
    (hhigh : ∀ j ∈ H, ∀ i ∈ B, 1 - v ≤ p j i)
    (hlow : ∀ j ∈ L, ∀ i ∈ Bᶜ, i ≠ j → p j i ≤ v)
    (hstrip : S.card ≤ m) :
    slack (fun i => ∑ j, p i j) B ≤ u * (n : ℝ)^2 + v * (n : ℝ)^2 + (m : ℝ) * n := by
  classical
  have hc (T : Finset (Fin n)) : (T.card : ℝ) ≤ n := by
    have h : T.card ≤ n := by simpa using Finset.card_le_univ T
    exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := by positivity
  have hb : (0 : ℝ) ≤ B.card := by positivity
  have hcross : (∑ i ∈ B, ∑ j, p i j) =
      (∑ i ∈ B, ∑ j ∈ B, p i j) + ∑ j ∈ Bᶜ, ∑ i ∈ B, p j i := by
    calc
      _ = ∑ i ∈ B, ((∑ j ∈ B, p i j) + ∑ j ∈ Bᶜ, p i j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_add_sum_compl B (p i)).symm
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm (f := p)]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hs i j
  have hinrow (i : Fin n) (hi : i ∈ B) :
      (B.card : ℝ) - 1 - (∑ j ∈ B, p i j) ≤ u * n := by
    have hcard : ((B.erase i).card : ℝ) = (B.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one]
    have hz := Finset.sum_erase_add B (p i) hi
    rw [hd i, add_zero] at hz
    have h := Finset.sum_le_sum (s := B.erase i) (f := fun _ => 1-u)
      (g := p i) (fun j hj => hinside i hi j (Finset.mem_erase.mp hj).2
        (Finset.mem_erase.mp hj).1.symm)
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    rw [hcard, hz] at h
    have hm := mul_le_mul_of_nonneg_left (show (B.card : ℝ) - 1 ≤ n by linarith [hc B]) hu
    nlinarith only [h, hm]
  have hin := Finset.sum_le_sum (s := B) (fun i hi => hinrow i hi)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hin
  have hinmul := mul_le_mul_of_nonneg_right (hc B) (mul_nonneg hu hn)
  have hextrow (j : Fin n) (hj : j ∈ Bᶜ) :
      min (∑ i, p j i) (B.card : ℝ) - (∑ i ∈ B, p j i) ≤
        v * n + if j ∈ S then (n : ℝ) else 0 := by
    by_cases hjs : j ∈ S
    · have hnon : 0 ≤ ∑ i ∈ B, p j i := Finset.sum_nonneg (fun i _ => hp₀ j i)
      have hmin := min_le_right (∑ i, p j i) (B.card : ℝ)
      simp only [hjs, if_true]
      linarith [hc B, mul_nonneg hv hn]
    · simp only [hjs, if_false, add_zero]
      rcases hcover j hj with hH | hL | hS
      · have h := Finset.sum_le_sum (s := B) (fun i hi => hhigh j hH i hi)
        simp only [Finset.sum_const, nsmul_eq_mul] at h
        have hmin := min_le_right (∑ i, p j i) (B.card : ℝ)
        have hm := mul_le_mul_of_nonneg_left (hc B) hv
        nlinarith only [h, hmin, hm]
      · have h := Finset.sum_le_sum (s := Bᶜ) (f := p j) (g := fun _ => v) (fun i hi => by
          by_cases hji : i = j
          · subst i
            rw [hd]
            exact hv
          · exact hlow j hL i hi hji)
        simp only [Finset.sum_const, nsmul_eq_mul] at h
        have hmin := min_le_left (∑ i, p j i) (B.card : ℝ)
        have heq := Finset.sum_add_sum_compl B (p j)
        have hm := mul_le_mul_of_nonneg_left (hc Bᶜ) hv
        linarith
      · exact (hjs hS).elim
  have hext := Finset.sum_le_sum (s := Bᶜ) (fun j hj => hextrow j hj)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hext
  simp only [Finset.sum_const, nsmul_eq_mul] at hext
  have hsc : (((Bᶜ).filter (fun j => j ∈ S)).card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_card (show (Bᶜ).filter (fun j => j ∈ S) ⊆ S from
      fun j hj => (Finset.mem_filter.mp hj).2)).trans hstrip
  have hsm := mul_le_mul_of_nonneg_right hsc hn
  have hem := mul_le_mul_of_nonneg_right (hc Bᶜ) (mul_nonneg hv hn)
  unfold slack
  rw [hcross]
  nlinarith only [hin, hinmul, hext, hsm, hem]

#print axioms split_slack_upper
end DegreeLikelihood

open scoped BigOperators

namespace ThinStrip

noncomputable def strip {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    (a w : ℝ) (r : ℕ) : Finset ι :=
  S.filter (fun i => a + (r : ℝ) * w ≤ β i ∧ β i < a + ((r : ℝ) + 1) * w)

theorem strip_disjoint {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    (a w : ℝ) (hw : 0 < w) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (strip S β a w r) (strip S β a w s) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hr := (Finset.mem_filter.mp hi).2
  have hs := (Finset.mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hrs with h | h
  · have hcast : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hcast hw.le
    linarith [hr.2, hs.1]
  · have hcast : (s : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hcast hw.le
    linarith [hs.2, hr.1]

theorem sum_strip_card_le {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    (a w : ℝ) (hw : 0 < w) (K : ℕ) :
    (∑ r : Fin K, (strip S β a w r.val).card) ≤ S.card := by
  classical
  let T (r : Fin K) := strip S β a w r.val
  have hd : (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint T := by
    intro r _ s _ hrs
    exact strip_disjoint S β a w hw (fun h => hrs (Fin.ext h))
  have hsub : Finset.univ.biUnion T ⊆ S := by
    intro i hi
    obtain ⟨r, _, hir⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hir).1
  change (∑ r : Fin K, (T r).card) ≤ S.card
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_card hsub

theorem exists_thin_strip {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    (a w : ℝ) (hw : 0 < w) (K : ℕ) (hK : 0 < K) :
    ∃ r : Fin K, K * (S.filter (fun i =>
      a + (r.val : ℝ) * w ≤ β i ∧
      β i < a + ((r.val : ℝ) + 1) * w)).card ≤ S.card := by
  classical
  let f (r : Fin K) := (strip S β a w r.val).card
  have hn : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ f hn
  refine ⟨r, ?_⟩
  change K * f r ≤ S.card
  have hsum : K * f r ≤ ∑ j : Fin K, f j := by
    simpa [nsmul_eq_mul] using
      (Finset.card_nsmul_le_sum Finset.univ f (f r) hr)
  exact hsum.trans (sum_strip_card_le S β a w hw K)

#print axioms strip_disjoint
#print axioms sum_strip_card_le
#print axioms exists_thin_strip

end ThinStrip

namespace DegreeLikelihood

theorem thinStripInput_checked : ThinStripInput := by
  intro V S β a w K hw hK
  exact ThinStrip.exists_thin_strip S β a w hw K hK

theorem slackUpperInput_checked : SlackUpperInput := by
  classical
  intro n p B D u v hu hv hs hd hp hinside hcase
  let H := Bᶜ.filter (fun j => ∀ i ∈ B, 1-v ≤ p j i)
  let L := Bᶜ.filter (fun j => ∀ i ∈ Bᶜ, i ≠ j → p j i ≤ v)
  have hc (j : Fin n) (hj : j ∈ Bᶜ) : j ∈ H ∨ j ∈ L ∨ j ∈ D := by
    rcases hcase j hj with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hj,h⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hj,h⟩))
    · exact Or.inr (Or.inr h)
  have hh (j : Fin n) (hj : j ∈ H) : ∀ i ∈ B, 1-v ≤ p j i :=
    (Finset.mem_filter.mp hj).2
  have hl (j : Fin n) (hj : j ∈ L) : ∀ i ∈ Bᶜ, i ≠ j → p j i ≤ v :=
    (Finset.mem_filter.mp hj).2
  have H := split_slack_upper p B H L D u v D.card hu hv hs hd
    (fun i j => (hp i j).1) (fun i j => (hp i j).2) hc hinside hh hl le_rfl
  have hnon : 0 ≤ v*(n : ℝ)^2 := by positivity
  nlinarith only [H,hnon]

/-- A repaired source statement for n≥3 and the closure of the finite
expected-degree row map. No reference is made to the disproved posted lemma. -/
theorem source_MLEq_repaired
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₃ : 0 < c₃) {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℝ)
    (hd : d ∈ closure (Set.range (fun β : Fin n → ℝ => dbar β)))
    (hdeg : ∀ i, c₂*((n : ℝ)-1) ≤ d i ∧ d i ≤ c₁*((n : ℝ)-1))
    (hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
      c₃*(n : ℝ)^2 ≤ slack d B) :
    ∃ β : Fin n → ℝ, MLEq d β ∧ ‖β‖ ≤ repairedMLEBound c₁ c₂ c₃ :=
  source_MLEq_repaired_from_finite_inputs thinStripInput_checked slackUpperInput_checked
    c₁ c₂ c₃ hc₁ hc₂ hc₃ hn d hd hdeg hslack

#print axioms thinStripInput_checked
#print axioms slackUpperInput_checked
#print axioms source_MLEq_repaired
end DegreeLikelihood



namespace DegreeLikelihood

theorem betaModel_matches_mean_polytope {n : ℕ} (β : Fin n → ℝ) :
    GivenDegreeSeq.MLE.betaModel β = GivenDegreeSeq.MeanPolytope.betaModel β := rfl

theorem degree_matches_mean_polytope {n : ℕ} (G : SimpleGraph (Fin n)) :
    GivenDegreeSeq.MLE.deg G = GivenDegreeSeq.MeanPolytope.degSeq G := rfl

theorem dbar_matches_mean_polytope {n : ℕ} (β : Fin n → ℝ) :
    GivenDegreeSeq.MLE.dbar β = GivenDegreeSeq.MeanPolytope.g β := rfl

/-- Bridge the already accepted canonical expected-degree theorem to the
MLE mission without using its Open alias. -/
theorem degree_in_closure_dbar_via_canonical {n : ℕ}
    (hr : GivenDegreeSeq.MeanPolytope.R n =
      Set.range (GivenDegreeSeq.MeanPolytope.g (n := n)))
    (hpoly : convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n) =
      closure (GivenDegreeSeq.MeanPolytope.R n))
    (G : SimpleGraph (Fin n)) :
    GivenDegreeSeq.MLE.deg G ∈ closure (Set.range (fun b : Fin n → ℝ => GivenDegreeSeq.MLE.dbar b)) := by
  change GivenDegreeSeq.MeanPolytope.degSeq G ∈
    closure (Set.range (GivenDegreeSeq.MeanPolytope.g (n := n)))
  rw [← hr, ← hpoly]
  exact subset_convexHull ℝ _ ⟨G,rfl⟩

#print axioms betaModel_matches_mean_polytope
#print axioms degree_in_closure_dbar_via_canonical
end DegreeLikelihood

namespace DegreeLikelihood

/-- Closure form of the repaired bound in the literal MLE probability model.
The argument supplies the already accepted canonical expected-degree range identity. -/
theorem source_MLEq_repaired_from_mean_range {n : ℕ}
    (hr : GivenDegreeSeq.MeanPolytope.R n =
      Set.range (GivenDegreeSeq.MeanPolytope.g (n := n)))
    (c₁ c₂ c₃ : ℝ) (hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₃ : 0 < c₃) (hn : 3 ≤ n) (d : Fin n → ℝ)
    (hd : d ∈ closure (GivenDegreeSeq.MLE.R n))
    (hdeg : ∀ i, c₂*((n : ℝ)-1) ≤ d i ∧ d i ≤ c₁*((n : ℝ)-1))
    (hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
      c₃*(n : ℝ)^2 ≤ slack d B) :
    ∃ β : Fin n → ℝ, MLEq d β ∧ ‖β‖ ≤ repairedMLEBound c₁ c₂ c₃ := by
  apply source_MLEq_repaired c₁ c₂ c₃ hc₁ hc₂ hc₃ hn d _ hdeg hslack
  change d ∈ closure (GivenDegreeSeq.MeanPolytope.R n) at hd
  rw [hr] at hd
  exact hd

#print axioms source_MLEq_repaired_from_mean_range
end DegreeLikelihood

namespace GivenDegreeSeq.MLE
open MeasureTheory
open scoped BigOperators NNReal
open Classical
noncomputable section

private theorem edge_nonneg {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    0 ≤ FixedPoint.edgeProb β i j := by
  unfold FixedPoint.edgeProb
  positivity

private theorem edge_le_one {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    FixedPoint.edgeProb β i j ≤ 1 := by
  unfold FixedPoint.edgeProb
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem weight_nonneg {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    0 ≤ graphWeight β G := by
  unfold graphWeight
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact edge_nonneg β i j
  · exact sub_nonneg.mpr (edge_le_one β i j)

private theorem edge_symm {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    FixedPoint.edgeProb β i j = FixedPoint.edgeProb β j i := by
  simp [FixedPoint.edgeProb, add_comm]

-- Use one Boolean coordinate for each strictly ordered vertex pair.
abbrev EdgeIndex (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def bits {n : ℕ} (G : SimpleGraph (Fin n)) : EdgeIndex n → Bool :=
  fun e => decide (G.Adj e.1.1 e.1.2)

def fromBits {n : ℕ} (x : EdgeIndex n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => ∃ h : i < j, x ⟨(i,j),h⟩ = true)

theorem bits_fromBits {n : ℕ} (x : EdgeIndex n → Bool) :
    bits (fromBits x) = x := by
  funext e
  obtain ⟨⟨i,j⟩,h⟩ := e
  simp [bits, fromBits, SimpleGraph.fromRel, h, not_lt_of_ge h.le, h.ne]

theorem fromBits_bits {n : ℕ} (G : SimpleGraph (Fin n)) :
    fromBits (bits G) = G := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [fromBits, bits, SimpleGraph.fromRel, h, not_lt_of_ge h.le, h.ne]
  · simp [fromBits, SimpleGraph.fromRel]
  · simp [fromBits, bits, SimpleGraph.fromRel, h, not_lt_of_ge h.le, h.ne', G.adj_comm i j]

def bitsEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (EdgeIndex n → Bool) :=
  ⟨bits, fromBits, fromBits_bits, bits_fromBits⟩

instance graphMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun G => by
    have h : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.Adj ⁻¹' ({G.Adj} : Set (Fin n → Fin n → Prop)) := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => congrArg SimpleGraph.Adj h, fun h => SimpleGraph.ext h⟩
    rw [h]
    exact SimpleGraph.measurable_adj (measurableSet_singleton _)⟩

open ProbabilityTheory

def edgeParam {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) : unitInterval :=
  ⟨FixedPoint.edgeProb β e.1.1 e.1.2, edge_nonneg β _ _, edge_le_one β _ _⟩

def edgeLaw {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) : Measure Bool :=
  bernoulliMeasure true false (edgeParam β e)

instance edgeLaw_probability {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) :
    IsProbabilityMeasure (edgeLaw β e) := by
  unfold edgeLaw
  infer_instance

theorem graphWeight_product {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    graphWeight β G = ∏ e : EdgeIndex n,
      (if G.Adj e.1.1 e.1.2 then FixedPoint.edgeProb β e.1.1 e.1.2
        else 1 - FixedPoint.edgeProb β e.1.1 e.1.2) := by
  unfold graphWeight
  let f : Fin n × Fin n → ℝ := fun e =>
    if G.Adj e.1 e.2 then FixedPoint.edgeProb β e.1 e.2 else 1 - FixedPoint.edgeProb β e.1 e.2
  change (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), f (i,j)) =
    ∏ e : EdgeIndex n, f e.val
  rw [← Finset.prod_subtype (p := fun e : Fin n × Fin n => e.1 < e.2)
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)) (by simp) f]
  simp only [Finset.prod_filter, Fintype.prod_prod_type]

theorem betaModel_singleton {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    betaModel β {G} = ENNReal.ofReal (graphWeight β G) := by
  unfold betaModel
  rw [Measure.finsetSum_apply _ _ {G}]
  simp [Measure.smul_apply, Measure.dirac_apply', Pi.single_apply, eq_comm]

theorem edgeLaw_singleton {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) (b : Bool) :
    edgeLaw β e {b} =
      ENNReal.ofReal (if b then FixedPoint.edgeProb β e.1.1 e.1.2
        else 1 - FixedPoint.edgeProb β e.1.1 e.1.2) := by
  cases b <;> simp [edgeLaw, edgeParam, unitInterval.toNNReal,
    unitInterval.symm, ENNReal.ofReal, Real.toNNReal_of_nonneg (edge_nonneg β _ _),
    Real.toNNReal_of_nonneg (sub_nonneg.mpr (edge_le_one β _ _))] <;> rfl

theorem betaModel_map_bits {n : ℕ} (β : Fin n → ℝ) :
    (betaModel β).map bits = Measure.pi (edgeLaw β) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable bits) (measurableSet_singleton x),
    Measure.pi_singleton]
  have h : bits ⁻¹' ({x} : Set (EdgeIndex n → Bool)) = {fromBits x} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro he
      rw [← fromBits_bits G, he]
    · rintro rfl
      exact bits_fromBits x
  rw [h, betaModel_singleton, graphWeight_product]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro e _
    rw [edgeLaw_singleton]
    have hb := congrFun (bits_fromBits x) e
    simp only [bits] at hb
    rw [← hb]
    simp
  · intro e _
    split_ifs
    · exact edge_nonneg β _ _
    · exact sub_nonneg.mpr (edge_le_one β _ _)

instance betaModel_probability {n : ℕ} (β : Fin n → ℝ) :
    IsProbabilityMeasure (betaModel β) := by
  constructor
  have h := congrArg (fun μ : Measure (EdgeIndex n → Bool) => μ Set.univ) (betaModel_map_bits β)
  rw [Measure.map_apply (measurable_of_countable bits) MeasurableSet.univ,
    Set.preimage_univ] at h
  exact h.trans (measure_univ (μ := Measure.pi (edgeLaw β)))

theorem betaModel_edge_marginal {n : ℕ} (β : Fin n → ℝ) (e : EdgeIndex n) :
    (betaModel β).map (fun G => bits G e) = edgeLaw β e := by
  have h := congrArg (Measure.map (Function.eval e)) (betaModel_map_bits β)
  rw [Measure.map_map (measurable_pi_apply e) (measurable_of_countable bits)] at h
  exact h.trans (measurePreserving_eval (edgeLaw β) e).map_eq

theorem betaModel_edges_independent {n : ℕ} (β : Fin n → ℝ) :
    iIndepFun (fun (e : EdgeIndex n) G => bits G e) (betaModel β) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun e => (measurable_of_countable (fun G : SimpleGraph (Fin n) => bits G e)).aemeasurable)).2
  change (betaModel β).map bits = Measure.pi (fun e => (betaModel β).map (fun G => bits G e))
  simp_rw [betaModel_edge_marginal]
  exact betaModel_map_bits β

abbrev StarIndex {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

def starEdge {n : ℕ} (i : Fin n) (j : StarIndex i) : EdgeIndex n :=
  if h : i < j.val then ⟨(i,j.val),h⟩
  else ⟨(j.val,i), lt_of_le_of_ne (le_of_not_gt h) j.property⟩

theorem starEdge_injective {n : ℕ} (i : Fin n) : Function.Injective (starEdge i) := by
  intro j k h
  apply Subtype.ext
  have h1 := congrArg (fun e : EdgeIndex n => e.val.1) h
  have h2 := congrArg (fun e : EdgeIndex n => e.val.2) h
  by_cases hj : i < j.val <;> by_cases hk : i < k.val <;>
    simp [starEdge, hj, hk] at h1 h2
  all_goals aesop

theorem starEdge_bits {n : ℕ} (i : Fin n) (j : StarIndex i) (G : SimpleGraph (Fin n)) :
    bits G (starEdge i j) = decide (G.Adj i j.val) := by
  by_cases h : i < j.val
  · simp [starEdge, bits, h]
  · simp [starEdge, bits, h, G.adj_comm i j.val]

theorem star_edges_independent {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    iIndepFun (fun (j : StarIndex i) (G : SimpleGraph (Fin n)) => decide (G.Adj i j.val))
      (betaModel β) := by
  have h := (betaModel_edges_independent β).precomp (starEdge_injective i)
  simpa only [starEdge_bits] using h

def boolReal (b : Bool) : ℝ := if b then 1 else 0

def starIndicator {n : ℕ} (i : Fin n) (j : StarIndex i) (G : SimpleGraph (Fin n)) : ℝ :=
  boolReal (decide (G.Adj i j.val))

theorem starIndicator_mean {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (j : StarIndex i) :
    (∫ G, starIndicator i j G ∂ betaModel β) = FixedPoint.edgeProb β i j.val := by
  have hm : (betaModel β).map (fun G => decide (G.Adj i j.val)) = edgeLaw β (starEdge i j) := by
    simpa only [starEdge_bits] using betaModel_edge_marginal β (starEdge i j)
  calc
    _ = ∫ b, boolReal b ∂ (betaModel β).map (fun G => decide (G.Adj i j.val)) := by
      exact (integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable boolReal).aestronglyMeasurable).symm
    _ = FixedPoint.edgeProb β i j.val := by
      rw [hm, edgeLaw, integral_bernoulliMeasure]
      simp [boolReal]
      by_cases h : i < j.val
      · simp [edgeParam, starEdge, h]
      · simp [edgeParam, starEdge, h, edge_symm β j.val i]

theorem degree_star_sum {n : ℕ} (i : Fin n) (G : SimpleGraph (Fin n)) :
    deg G i = ∑ j : StarIndex i, starIndicator i j G := by
  unfold deg
  rw [SimpleGraph.degree_eq_sum_if_adj]
  calc
    _ = ∑ j ∈ Finset.univ.erase i, if G.Adj i j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_erase_add _ (fun j => if G.Adj i j then (1 : ℝ) else 0)
        (Finset.mem_univ i)]
      simp
    _ = ∑ j : StarIndex i, (if G.Adj i j.val then (1 : ℝ) else 0) :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by simp [starIndicator, boolReal]

theorem dbar_star_sum {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    dbar β i = ∑ j : StarIndex i, FixedPoint.edgeProb β i j.val := by
  unfold dbar
  exact Finset.sum_subtype (Finset.univ.erase i) (by simp) (FixedPoint.edgeProb β i)

theorem star_centered_independent {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (sign : ℝ) :
    iIndepFun (fun (j : StarIndex i) G =>
      sign * (starIndicator i j G - FixedPoint.edgeProb β i j.val)) (betaModel β) := by
  exact (star_edges_independent β i).comp
    (fun j b => sign * (boolReal b - FixedPoint.edgeProb β i j.val))
    (fun _ => measurable_of_countable _)

theorem star_centered_subgaussian {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (j : StarIndex i) :
    HasSubgaussianMGF (fun G => starIndicator i j G - FixedPoint.edgeProb β i j.val)
      (1/4 : ℝ≥0) (betaModel β) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := betaModel β)
    (X := starIndicator i j) (a := 0) (b := 1)
    (measurable_of_countable _).aemeasurable (ae_of_all _ fun G => by
      unfold starIndicator boolReal
      split_ifs <;> norm_num)
  rw [starIndicator_mean] at h
  convert h using 1; norm_num

theorem star_card {n : ℕ} (i : Fin n) : Fintype.card (StarIndex i) = n - 1 := by
  change Fintype.card {j : Fin n // ¬ j = i} = n - 1
  rw [Fintype.card_subtype_compl]
  simp

theorem degree_tail_signed {n : ℕ} (β : Fin n → ℝ) (i : Fin n)
    (t : ℝ) (ht : 0 ≤ t) (sign : ℝ) (hs : sign = 1 ∨ sign = -1) :
    (betaModel β).real {G | t ≤ sign * (deg G i - dbar β i)}
      ≤ Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) := by
  have hb : ∀ j ∈ (Finset.univ : Finset (StarIndex i)),
      HasSubgaussianMGF (fun G => sign * (starIndicator i j G - FixedPoint.edgeProb β i j.val))
        (1/4 : ℝ≥0) (betaModel β) := by
    intro j _
    rcases hs with rfl | rfl
    · simpa using star_centered_subgaussian β i j
    · have hneg := (star_centered_subgaussian β i j).neg
      change HasSubgaussianMGF
        (fun G => -(starIndicator i j G - FixedPoint.edgeProb β i j.val))
        (1/4 : ℝ≥0) (betaModel β) at hneg
      simpa only [neg_one_mul] using hneg
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (star_centered_independent β i sign) hb ht
  have he : {G | t ≤ ∑ j : StarIndex i,
      sign * (starIndicator i j G - FixedPoint.edgeProb β i j.val)} =
      {G | t ≤ sign * (deg G i - dbar β i)} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← degree_star_sum, ← dbar_star_sum]
  rw [he] at h
  convert h using 2
  push_cast
  simp
  ring

theorem degree_abs_tail {n : ℕ} (β : Fin n → ℝ) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    (betaModel β).real {G | t ≤ |deg G i - dbar β i|}
      ≤ 2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) := by
  have he : {G | t ≤ |deg G i - dbar β i|} =
      {G | t ≤ 1 * (deg G i - dbar β i)} ∪
      {G | t ≤ (-1) * (deg G i - dbar β i)} := by
    ext G
    simp [le_abs]
  rw [he]
  calc
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) +
        Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) :=
      add_le_add (degree_tail_signed β i t ht 1 (Or.inl rfl))
        (degree_tail_signed β i t ht (-1) (Or.inr rfl))
    _ = _ := by ring

theorem degree_uniform_tail {n : ℕ} (β : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (betaModel β).real {G | ∃ i, t ≤ |deg G i - dbar β i|}
      ≤ (n : ℝ) * (2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ))) := by
  have he : {G | ∃ i, t ≤ |deg G i - dbar β i|} =
      ⋃ i, {G | t ≤ |deg G i - dbar β i|} := by ext G; simp
  rw [he]
  calc
    _ ≤ ∑ i : Fin n, (betaModel β).real {G | t ≤ |deg G i - dbar β i|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum (fun i _ => degree_abs_tail β i t ht)
    _ = _ := by simp

theorem degree_uniform_half_threshold {n : ℕ} (β : Fin n → ℝ) (hn : 2 ≤ n) :
    (betaModel β).real {G | ∃ i,
      Real.sqrt (6 * (n : ℝ) * Real.log n) / 2 ≤ |deg G i - dbar β i|}
      ≤ 2 / (n : ℝ)^2 := by
  let t := Real.sqrt (6 * (n : ℝ) * Real.log n) / 2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hd : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hdle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsq : t^2 = 6 * (n : ℝ) * Real.log n / 4 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have he : -2 * t^2 / ((n - 1 : ℕ) : ℝ) ≤ -3 * Real.log n := by
    apply (div_le_iff₀ hd).2
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hdle) hl]
  change (betaModel β).real {G | ∃ i, t ≤ |deg G i - dbar β i|} ≤ _
  calc
    _ ≤ (n : ℝ) * (2 * Real.exp (-2 * t^2 / ((n - 1 : ℕ) : ℝ))) :=
      degree_uniform_tail β t ht
    _ ≤ (n : ℝ) * (2 * Real.exp (-3 * Real.log n)) := by gcongr
    _ = _ := by
      rw [show -3 * Real.log (n : ℝ) = -(3 * Real.log (n : ℝ)) by ring,
        Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn0]
      field_simp

end
end GivenDegreeSeq.MLE
#print axioms GivenDegreeSeq.MLE.bitsEquiv

#print axioms GivenDegreeSeq.MLE.betaModel_map_bits

#print axioms GivenDegreeSeq.MLE.betaModel_probability
#print axioms GivenDegreeSeq.MLE.betaModel_edge_marginal
#print axioms GivenDegreeSeq.MLE.star_edges_independent

#print axioms GivenDegreeSeq.MLE.starIndicator_mean
#print axioms GivenDegreeSeq.MLE.degree_star_sum
#print axioms GivenDegreeSeq.MLE.star_centered_subgaussian

#print axioms GivenDegreeSeq.MLE.degree_abs_tail
#print axioms GivenDegreeSeq.MLE.degree_uniform_tail

#print axioms GivenDegreeSeq.MLE.degree_uniform_half_threshold

open MeasureTheory
open scoped ENNReal
namespace DegreeLikelihood

theorem uniform_good_event (n : ℕ) (hn : 2 ≤ n) (β : Fin n → ℝ) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)^2) ≤
      betaModel β {G | ∀ i, |deg G i - dbar β i| ≤
          Real.sqrt (6 * (n : ℝ) * Real.log n)/2} := by
  let t := Real.sqrt (6 * (n : ℝ) * Real.log n)/2
  let bad : Set (SimpleGraph (Fin n)) := {G | ∃ i, t ≤ |deg G i - dbar β i|}
  have hb : (betaModel β).real bad ≤ 2/(n : ℝ)^2 :=
    GivenDegreeSeq.MLE.degree_uniform_half_threshold β hn
  have hfinite : betaModel β bad ≠ ∞ := measure_ne_top _ _
  have hb' : betaModel β bad ≤ ENNReal.ofReal (2/(n : ℝ)^2) := by
    rw [← ofReal_measureReal hfinite]
    exact ENNReal.ofReal_le_ofReal hb
  have hsub : badᶜ ⊆ {G | ∀ i, |deg G i - dbar β i| ≤ t} := by
    intro G hG i
    have hG' : G ∉ bad := hG
    exact (lt_of_not_ge (fun h => hG' ⟨i,h⟩)).le
  apply le_trans ?_ (measure_mono hsub)
  rw [measure_compl (Set.to_countable bad).measurableSet hfinite, measure_univ,
    ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left hb' _

end DegreeLikelihood



open Filter MeasureTheory GivenDegreeSeq.FixedPoint GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- Theorem 1.3 from four named inputs. The saturated cutoff, large/small
dimension boundary, and dependence of constants only on L are explicit. -/
theorem theorem_1_3_from_concentration_and_existing_bridges
    (conc : ∀ n : ℕ, 2 ≤ n → ∀ β : Fin n → ℝ,
      ENNReal.ofReal (1 - 2 / (n : ℝ)^2) ≤
        betaModel β {G | ∀ i, |deg G i - dbar β i| ≤
          Real.sqrt (6 * (n : ℝ) * Real.log n)/2})
    (closure_deg : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      deg G ∈ closure (Set.range (fun b : Fin n → ℝ => dbar b)))
    (step : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin n → ℝ, (∀ i, 0 < d i) →
      ∀ (β : Fin n → ℝ) (i : Fin n), (β - phi d β) i = Real.log (dbar β i / d i))
    (fixed : ∃ C : ℝ → ℝ → ℝ, Continuous (Function.uncurry C) ∧
      ∀ n : ℕ, 3 ≤ n → ∀ d : Fin n → ℝ, (∀ i, 0 < d i) →
      ∀ b : Fin n → ℝ, MLEq d b →
        (∀ w : Fin n → ℝ, MLEq d w → w = b) ∧
        ∀ x : Fin n → ℝ, ‖x-b‖ ≤ C ‖b‖ ‖x‖ * ‖x-phi d x‖) :
    ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ β : Fin n → ℝ,
      (∀ i, |β i| ≤ L) → ENNReal.ofReal (1 - C / (n : ℝ)^2) ≤
      betaModel β {G | ∃ b : Fin n → ℝ, MLEq (deg G) b ∧
        (∀ w : Fin n → ℝ, MLEq (deg G) w → w = b) ∧
          ‖b-β‖ ≤ C*Real.sqrt (Real.log n/n)} := by
  obtain ⟨F,hF,hfixed⟩ := fixed
  intro L hL
  let δ := lowerProb L
  have hδ₀ : 0 < δ := lowerProb_pos L
  have hδ₁ : δ < 1 := lowerProb_lt_one L
  let c₂ := δ/2
  let c₁ := 1-δ/2
  let c := c₂/2
  let q := δ*c^2
  have hc₂ : c₂ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [c₂]; exact ⟨by linarith, by linarith⟩
  have hc₁ : c₁ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [c₁]; exact ⟨by linarith, by linarith⟩
  have hc : 0 < c := by dsimp [c]; exact div_pos hc₂.1 (by norm_num)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨N₁,hN₁,hN₁deg⟩ := degree_radius_eventually_small hδ₀
  obtain ⟨N₂,hN₂,hN₂surplus⟩ := degree_radius_eventually_small
    (show 0 < q/2 by positivity)
  let N := max 3 (max N₁ N₂)
  let M := repairedMLEBound c₁ c₂ (q/2)
  have hbox : IsCompact (Set.Icc (0 : ℝ) M ×ˢ Set.Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨F₀,hF₀⟩ := (hbox.image hF).bddAbove
  let F₁ := max F₀ 0
  let C := max 2 (max (N^2) (F₁*(6/δ)))
  have hC₂ : 2 ≤ C := le_max_left _ _
  have hCN : N^2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCF : F₁*(6/δ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, by linarith, ?_⟩
  intro n hn β hβ
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hnN : N < (n : ℝ)
  · have hn₃ : (3 : ℝ) ≤ n := (le_max_left 3 _).trans hnN.le
    have hn₃' : 3 ≤ n := by exact_mod_cast hn₃
    have hn₂ : 2 ≤ n := by omega
    have hN₁n : N₁ < (n : ℝ) := ((le_max_left N₁ N₂).trans (le_max_right _ _)).trans_lt hnN
    have hN₂n : N₂ < (n : ℝ) := ((le_max_right N₁ N₂).trans (le_max_right _ _)).trans_lt hnN
    have hdegree := hN₁deg n hN₁n
    have hsurplus := hN₂surplus n hN₂n
    apply (ENNReal.ofReal_le_ofReal (show 1-C/(n : ℝ)^2 ≤ 1-2/(n : ℝ)^2 by
      exact sub_le_sub_left (div_le_div_of_nonneg_right hC₂ (by positivity)) _)).trans
    apply (conc n hn₂ β).trans
    apply measure_mono
    intro G hG
    let d := deg G
    let x := Real.sqrt (6*(n : ℝ)*Real.log n)
    have hG' : ∀ i, |d i - dbar β i| ≤ x/2 := hG
    have hd : ∀ i, c₂*((n : ℝ)-1) ≤ d i ∧ d i ≤ c₁*((n : ℝ)-1) := by
      intro i
      have hm := dbar_degree_margins β L hβ i
      have he := abs_le.mp (hG' i)
      change δ/2*((n : ℝ)-1) ≤ d i ∧ d i ≤ (1-δ/2)*((n : ℝ)-1)
      change x ≤ δ*((n : ℝ)-1) at hdegree
      change δ*((n : ℝ)-1) ≤ dbar β i ∧ dbar β i ≤ (1-δ)*((n : ℝ)-1) at hm
      constructor <;> nlinarith only [hm.1, hm.2, he.1, he.2, hdegree]
    have hslack : ∀ B : Finset (Fin n), c₂/2*(n : ℝ) ≤ (B.card : ℝ) →
        q/2*(n : ℝ)^2 ≤ slack d B := by
      intro B hB
      have H := observed_beta_slack hn₂ β L c hc.le hβ d hG' B hB
      change q*(n : ℝ)^2-(n : ℝ)*x ≤ slack d B at H
      change x ≤ q/2*((n : ℝ)-1) at hsurplus
      have H2 := mul_le_mul_of_nonneg_left hsurplus hn₀.le
      have H3 : 0 ≤ (q/2)*(n : ℝ) := by positivity
      nlinarith only [H,H2,H3]
    obtain ⟨b,hb,hbM⟩ := source_MLEq_repaired c₁ c₂ (q/2) hc₁ hc₂
      (by positivity) hn₃' d (closure_deg G) hd hslack
    have hδn : 0 < c₂*((n : ℝ)-1) :=
      mul_pos hc₂.1 (by linarith)
    have hdp (i : Fin n) : 0 < d i := hδn.trans_le (hd i).1
    obtain ⟨hunique,herr⟩ := hfixed n hn₃' d hdp b hb
    have hβL : ‖β‖ ≤ L := (pi_norm_le_iff_of_nonneg hL).mpr
      (fun i => by simpa [Real.norm_eq_abs] using hβ i)
    have hFB : F ‖b‖ ‖β‖ ≤ F₁ := by
      apply (hF₀ ?_).trans (le_max_left _ _)
      exact ⟨(‖b‖,‖β‖),⟨⟨norm_nonneg _,hbM⟩,⟨norm_nonneg _,hβL⟩⟩,rfl⟩
    have hfirst := first_step_norm_le_of_degree_floor β (phi d β) (dbar β) d
        (c₂*((n : ℝ)-1)) (x/2) hδn (by dsimp [x]; positivity)
      (fun i => by
        have hmean := (dbar_degree_margins β L hβ i).1
        change δ*((n : ℝ)-1) ≤ dbar β i at hmean
        exact (mul_le_mul_of_nonneg_right (show c₂ ≤ δ by dsimp [c₂]; linarith) (by linarith)).trans hmean)
      (fun i => (hd i).1) (fun i => by rw [abs_sub_comm]; exact hG' i) (step n hn₂ d hdp β)
    have hscale := first_step_scale hn₂ hδ₀
    have he := hfirst.trans (show (x/2)/(c₂*((n : ℝ)-1)) ≤
        (6/δ)*Real.sqrt (Real.log n/n) by
      dsimp [c₂,x]
      convert hscale using 2 <;> ring)
    refine ⟨b,hb,hunique,?_⟩
    rw [norm_sub_rev]
    calc
      ‖β-b‖ ≤ F ‖b‖ ‖β‖ * ‖β-phi d β‖ := herr β
      _ ≤ F₁*‖β-phi d β‖ := mul_le_mul_of_nonneg_right hFB (norm_nonneg _)
      _ ≤ F₁*((6/δ)*Real.sqrt (Real.log n/n)) :=
        mul_le_mul_of_nonneg_left he (le_max_right _ _)
      _ = (F₁*(6/δ))*Real.sqrt (Real.log n/n) := by ring
      _ ≤ C*Real.sqrt (Real.log n/n) := mul_le_mul_of_nonneg_right hCF (Real.sqrt_nonneg _)
  · have hnN' : (n : ℝ) ≤ N := le_of_not_gt hnN
    have hs : (n : ℝ)^2 ≤ C := (pow_le_pow_left₀ hn₀.le hnN' 2).trans hCN
    have hr : 1 ≤ C / (n : ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using hs)
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le

#print axioms theorem_1_3_from_concentration_and_existing_bridges
end DegreeLikelihood

open GivenDegreeSeq.FixedPoint GivenDegreeSeq.MLE
theorem solution :
    ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ β : Fin n → ℝ, (∀ i, |β i| ≤ L) →
      ENNReal.ofReal (1 - C / (n : ℝ) ^ 2) ≤
        betaModel β {G | ∃ βhat : Fin n → ℝ, GivenDegreeSeq.FixedPoint.MLEq (deg G) βhat ∧
          (∀ b : Fin n → ℝ, GivenDegreeSeq.FixedPoint.MLEq (deg G) b → b = βhat) ∧
          ‖βhat - β‖ ≤ C * Real.sqrt (Real.log n / n)} := by
  apply DegreeLikelihood.theorem_1_3_from_concentration_and_existing_bridges
    DegreeLikelihood.uniform_good_event
  · intro n G
    exact DegreeLikelihood.degree_in_closure_dbar_via_canonical
      (GivenDegreeSeq.MeanPolytope.expected_degree_eq_g (n := n)).2
      (GivenDegreeSeq.MeanPolytope.theorem_1_4 n) G
  · exact GivenDegreeSeq.MLE.x0_sub_x1_at_beta
  · obtain ⟨Θ,C,_,hC,h⟩ := GivenDegreeSeq.MLE.theorem_1_5
    refine ⟨C,hC,?_⟩
    intro n hn d hd b hb
    exact ((h n hn d hd).1 b hb).2.2

#print axioms solution
