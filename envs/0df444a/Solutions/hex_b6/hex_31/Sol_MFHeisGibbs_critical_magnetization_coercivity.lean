-- Prove2me | solution 1 for MFHeisGibbs.critical_magnetization_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:57:57.036917+00:00
-- url     : https://prove2.me/submissions/78ee61bb-e003-422a-8da1-f91e6c912305

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
noncomputable section
set_option maxHeartbeats 2400000
section
namespace PhaseDiagram
open Finset
theorem block_second_moment (p : ℕ → ℝ) (N d : ℕ) (a : ℝ)
    (hd : 1 ≤ d) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : ∀ i ≤ N, 0 ≤ p i) (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (hshift : ∀ i, 8*d ≤ i → i+d ≤ N → p (i+d) ≤ p i / 4) :
    ∑ i ∈ range (N+1), ((i:ℝ)+a)^2 * p i ≤ 200 * (d:ℝ)^2 := by
  classical
  let w (i : ℕ) := ((i:ℝ)+a)^2 * p i
  let S := range (N+1)
  let H := S.filter fun i => 9*d ≤ i
  have hp' (i) (hi : i ∈ S) := hp i (by simpa [S] using hi)
  have hw (i) (hi : i ∈ S) : 0 ≤ w i := mul_nonneg (sq_nonneg _) (hp' i hi)
  have tail (i) (hi : i ∈ H) : w i ≤ w (i-d)/2 := by
    have hiN : i ≤ N := by simpa [S] using (mem_filter.mp hi).1
    have hil := (mem_filter.mp hi).2
    have hlow : 8*d ≤ i-d := by omega
    have hidx : i-d+d=i := by omega
    have h := hshift (i-d) hlow (by omega)
    rw [hidx] at h
    have hlowR : 8*(d:ℝ) ≤ ((i-d:ℕ):ℝ) := by exact_mod_cast hlow
    have hidxR : ((i-d:ℕ):ℝ)+(d:ℝ)=(i:ℝ) := by exact_mod_cast hidx
    have hh : ((i:ℝ)+a)^2 ≤ 2*(((i-d:ℕ):ℝ)+a)^2 := by
      have hc : 0 ≤ ((i-d:ℕ):ℝ)+a := by positivity
      have hd' : 0 ≤ (d:ℝ) := by positivity
      nlinarith only [hidxR, sq_nonneg (((i-d:ℕ):ℝ)+a), sq_nonneg (d:ℝ),
        mul_nonneg (by linarith : 0 ≤ (((i-d:ℕ):ℝ)+a)-8*(d:ℝ))
          (by linarith : 0 ≤ (((i-d:ℕ):ℝ)+a)+(d:ℝ)),
        show ((i:ℝ)+a)^2=((((i-d:ℕ):ℝ)+a)+(d:ℝ))^2 by rw [← hidxR]; ring]
    unfold w
    calc
      _ ≤ ((i:ℝ)+a)^2 * (p (i-d) / 4) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hh (hp (i-d) (by omega))]
  have sumTail : ∑ i ∈ H, w i ≤ (∑ i ∈ S, w i)/2 := by
    calc
      _ ≤ ∑ i ∈ H, w (i-d)/2 := sum_le_sum tail
      _ = (∑ i ∈ H.image (fun i => i-d), w i)/2 := by
        rw [sum_image, sum_div]
        intro i hi j hj hij
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        change i-d = j-d at hij
        omega
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => hw i hi)
        rintro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        have := (mem_filter.mp hi).1
        simp [S] at this ⊢
        omega
  have low : ∑ i ∈ S.filter (fun i => ¬ (9*d ≤ i)), w i ≤ 100*(d:ℝ)^2 := by
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => ¬ (9*d ≤ i)), (100*(d:ℝ)^2)*p i := by
        apply sum_le_sum
        intro i hi
        have hil := (mem_filter.mp hi).2
        have hi' : (i:ℝ) ≤ 9*(d:ℝ) := by exact_mod_cast (show i ≤ 9*d by omega)
        have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
        unfold w
        apply mul_le_mul_of_nonneg_right _ (hp' i (mem_filter.mp hi).1)
        nlinarith [sq_le_sq' (by linarith : -(10*(d:ℝ)) ≤ (i:ℝ)+a)
          (by linarith : (i:ℝ)+a ≤ 10*(d:ℝ))]
      _ = 100*(d:ℝ)^2 * ∑ i ∈ S.filter (fun i => ¬ (9*d ≤ i)), p i := (mul_sum ..).symm
      _ ≤ 100*(d:ℝ)^2 * ∑ i ∈ S, p i := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ => hp' i hi)
      _ = _ := by simp [S,hnorm]
  have hall := sum_filter_add_sum_filter_not S (fun i => 9*d ≤ i) w
  change (∑ i ∈ H, w i) + _ = _ at hall
  change ∑ i ∈ S, w i ≤ _
  linarith
end PhaseDiagram
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring
theorem spinSectorDimension_eq (k j : ℕ) :
    (spinSectorDimension k j : ℝ) =
      ((j : ℝ) + 1) ^ 2 / ((k : ℝ) + j + 1) * (2 * k + j).choose k := by
  have h : (spinSectorDimension k j : ℝ) * (k + j + 1 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (2 * k + j).choose k := by
    exact_mod_cast spinSectorDimension_mul k j
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  exact h
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2
noncomputable def spinGibbsWeight (n : ℕ+) (β : ℝ) (k : SpinLevel n) : ℝ :=
  spinSectorDimension k (twiceSectorSpin n k) *
    Real.exp (-β * workingEnergy n ((twiceSectorSpin n k : ℝ) / 2))
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))
noncomputable def spinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β v u - if v = u then ∑ w, spinJumpRate n β w u else 0
theorem spinProposal_balance (k j : ℕ) :
    (spinSectorDimension (k + 1) j : ℝ) * spinUpProposal (k + 1) j =
      (spinSectorDimension k (j + 2) : ℝ) * spinDownProposal k (j + 2) := by
  let n := 2 * (k + 1) + j
  have hn : 2 * k + (j + 2) = n := by dsimp [n]; omega
  have hk : n - k = k + j + 2 := by dsimp [n]; omega
  have h := Nat.choose_succ_right_eq n k
  rw [hk] at h
  have hr : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (k + j + 2) := by
    exact_mod_cast h
  rw [spinSectorDimension_eq, spinSectorDimension_eq, hn]
  change _ * (n.choose (k + 1) : ℝ) * _ = _
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc : (0 : ℝ) < k + j + 2 := by positivity
  calc
    _ = ((j : ℝ) + 1) * (j + 3) / 2 * ((n.choose (k + 1) : ℝ) * (k + 1) / (k + j + 2)) := by
      field_simp
      ring
    _ = _ := by
      rw [hr]
      field_simp
      ring
private theorem boltzmann_acceptance (β a b : ℝ) :
    Real.exp (-β * a) * spinAcceptance β (b - a) =
      Real.exp (-β * b) * spinAcceptance β (a - b) := by
  simp only [spinAcceptance, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  rw [show -β * a + -β * (b - a) = -β * b by ring,
    show -β * b + -β * (a - b) = -β * a by ring, min_comm]
private theorem spinJumpRate_balance_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    spinGibbsWeight n β u * spinJumpRate n β v u =
      spinGibbsWeight n β v * spinJumpRate n β u v := by
  have hv : v.val ≠ u.val + 1 := by omega
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  let a := workingEnergy n ((twiceSectorSpin n u : ℝ) / 2)
  let b := workingEnergy n ((twiceSectorSpin n v : ℝ) / 2)
  simp only [spinGibbsWeight, spinJumpRate, if_pos hu, if_neg hv]
  have hp : (spinSectorDimension u (twiceSectorSpin n u) : ℝ) *
      spinUpProposal u (twiceSectorSpin n u) =
      (spinSectorDimension v (twiceSectorSpin n v) : ℝ) *
        spinDownProposal v (twiceSectorSpin n v) :=
    by rw [hj, hu]; exact spinProposal_balance _ _
  change _ * Real.exp (-β * a) * (_ * spinAcceptance β (b - a)) =
    _ * Real.exp (-β * b) * (_ * spinAcceptance β (a - b))
  simpa only [mul_mul_mul_comm] using congrArg₂ (· * ·) hp (boltzmann_acceptance β a b)
theorem spinRate_detailed_balance (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinGibbsWeight n β u * spinRate n β v u = spinGibbsWeight n β v * spinRate n β u v := by
  by_cases heq : v = u
  · subst v; rfl
  simp only [spinRate, if_neg heq, if_neg (Ne.symm heq), sub_zero]
  by_cases hup : u.val = v.val + 1
  · exact spinJumpRate_balance_up n β v u hup
  by_cases hdown : v.val = u.val + 1
  · exact (spinJumpRate_balance_up n β u v hdown).symm
  simp [spinJumpRate, hup, hdown]
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))
theorem spinGibbsWeight_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) : 0 < spinGibbsWeight n β u :=
  mul_pos (Nat.cast_pos.mpr (spinSectorDimension_pos _ _)) (Real.exp_pos _)
noncomputable def spinProbability (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  spinGibbsWeight n β u / ∑ w, spinGibbsWeight n β w
theorem spinProbability_sum (n : ℕ+) (β : ℝ) : ∑ u, spinProbability n β u = 1 := by
  have hz : 0 < ∑ u, spinGibbsWeight n β u :=
    Finset.sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) Finset.univ_nonempty
  simp only [spinProbability, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hz.ne']
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl
theorem spinRate_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hv : v.val = u.val + 1) :
    (n : ℕ) * Real.exp (-β) / 12 ≤ spinRate n β v u := by
  have hne : v ≠ u := by intro he; subst v; omega
  rw [spinRate, if_neg hne, sub_zero, spinJumpRate_down n β v u hv]
  let j := twiceSectorSpin n u
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hjNat : 2 ≤ j := by dsimp [j]; omega
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hjNat
  have hnr : 2 * (u.val : ℝ) + j = (n : ℕ) := by exact_mod_cast h₁
  have hnp : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : (j : ℝ) / (n : ℕ) ≤ 1 :=
    (div_le_one hnp).mpr (by linarith [show (0 : ℝ) ≤ u.val by positivity])
  have hacc : Real.exp (-β) ≤ spinAcceptance β (j / (n : ℕ)) := by
    apply le_min (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hq)]
  have hfrac : (1/3 : ℝ) ≤ ((j : ℝ) - 1) / (j + 1) := by
    rw [le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)]
    linarith
  have hprop : (n : ℕ) / 12 ≤ spinDownProposal u j := by
    unfold spinDownProposal
    calc
      ((n : ℕ) : ℝ) / 12 ≤ (1 / 3) * (u.val + (j : ℝ) + 1) / 2 := by linarith
      _ ≤ _ := by gcongr
  calc
    _ = (((n : ℕ) : ℝ) / 12) * Real.exp (-β) := by ring
    _ ≤ _ := mul_le_mul hprop hacc (Real.exp_pos _).le
      (le_trans (by positivity : (0 : ℝ) ≤ (n : ℕ) / 12) hprop)
theorem spinRate_eq_jump_sub_exit (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinRate n β v u = spinJumpRate n β v u -
      if v = u then ∑ w, spinJumpRate n β w u else 0 := rfl
theorem spinJumpRate_eq_zero_of_nonadjacent (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (h₁ : u.val ≠ v.val + 1) (h₂ : v.val ≠ u.val + 1) :
    spinJumpRate n β v u = 0 := by simp [spinJumpRate, h₁, h₂]
theorem spinJumpRate_le_size (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u ≤ (n : ℝ) := by
  let j := twiceSectorSpin n u
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hcount : (2 : ℝ) * u.val + j = n := by exact_mod_cast twiceSectorSpin_add n u
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) ≤ u.val := by positivity
  have hacc (ω : ℝ) : spinAcceptance β ω ≤ 1 := min_le_left ..
  by_cases h₁ : u.val = v.val + 1
  · rw [spinJumpRate_up n β v u h₁]
    have hprop : spinUpProposal u j ≤ n := by
      have hq : ((j : ℝ) + 3) / (j + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold spinUpProposal
      linarith only [mul_le_mul_of_nonneg_right hq hk, hcount, hj, hk]
    exact (mul_le_of_le_one_right (by unfold spinUpProposal; positivity) (hacc _)).trans hprop
  by_cases h₂ : v.val = u.val + 1
  · rw [spinJumpRate_down n β v u h₂]
    have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hpos : (0 : ℝ) ≤ j - 1 := sub_nonneg.mpr (by exact_mod_cast hjp)
    have hprop : spinDownProposal u j ≤ n := by
      have hq : ((j : ℝ) - 1) / (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold spinDownProposal
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ u.val + j + 1),
        hcount, hk, hn]
    exact (mul_le_of_le_one_right (by unfold spinDownProposal; positivity) (hacc _)).trans hprop
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂]
  positivity
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
noncomputable def spinLogRatio (n β t : ℝ) : ℝ :=
  β * t / n + Real.log (n + 2 - t) - Real.log (n + 2 + t) +
    2 * (Real.log (t + 1) - Real.log (t - 1))
theorem hasDerivAt_spinLogRatio {n β t : ℝ} (hn : 0 < n) (ht : 1 < t) (htn : t ≤ n) :
    HasDerivAt (spinLogRatio n β)
      (β / n - 2 * (n + 2) / ((n + 2) ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1)) t := by
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have htp : 0 < t + 1 := by linarith
  have htm : 0 < t - 1 := by linarith
  have h := (((((hasDerivAt_id t).const_mul β).div_const n).add
    (((hasDerivAt_id t).const_sub (n + 2)).log hm.ne')).sub
    (((hasDerivAt_id t).const_add (n + 2)).log hp.ne')).add
    (((((hasDerivAt_id t).add_const 1).log htp.ne').sub
      (((hasDerivAt_id t).sub_const 1).log htm.ne')).const_mul 2)
  change HasDerivAt _ _ _ at h
  convert h using 1 <;> first | rfl | skip
  · simp only [id_eq, mul_one]
    rw [show (n + 2) ^ 2 - t ^ 2 = (n + 2 - t) * (n + 2 + t) by ring,
      show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
    field_simp
    ring
theorem deriv_spinLogRatio_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t ≤ n) :
    deriv (spinLogRatio n β) t ≤ (β - 2) / n - 1 / (n * Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith
  let a := n + 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hta : t < a := by dsimp [a]; linarith
  have hden : 0 < a ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hta) (add_pos ha ht0)]
  have hdent : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have h₁ : 2 / a + 2 * t ^ 2 / a ^ 3 ≤ 2 * a / (a ^ 2 - t ^ 2) := by
    rw [le_div_iff₀ hden]
    field_simp
    nlinarith [sq_nonneg (t ^ 2)]
  have h₂ : 4 / t ^ 2 ≤ 4 / (t ^ 2 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  have ha' : a ^ 3 ≤ 8 * n ^ 3 := by
    have hle : a ≤ 2 * n := by dsimp [a]; linarith
    calc
      _ ≤ (2 * n) ^ 3 := pow_le_pow_left₀ ha.le hle 3
      _ = _ := by ring
  have h₃ : t ^ 2 / (4 * n ^ 3) ≤ 2 * t ^ 2 / a ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  let u := Real.sqrt n
  have hu : 0 < u := Real.sqrt_pos.mpr hn0
  have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
  have hu4 : 4 ≤ u := by nlinarith
  have h₄ : 2 / (n * u) ≤ t ^ 2 / (4 * n ^ 3) + 4 / t ^ 2 := by
    rw [← hsq]
    field_simp
    nlinarith only [sq_nonneg (t ^ 2 - 4 * u ^ 3)]
  have h₅ : 2 / n - 1 / (n * u) ≤ 2 / a := by
    rw [sub_le_iff_le_add]
    field_simp
    dsimp only [a]
    nlinarith [sq_nonneg (u - 2)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * a / (a ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  rw [sub_div]
  change _ ≤ β / n - 2 / n - 1 / (n * u)
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅
theorem log_spinProbability_sub_log (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    Real.log (spinProbability n β v) - Real.log (spinProbability n β u) =
      spinLogRatio n β (twiceSectorSpin n u + 2) := by
  let j := twiceSectorSpin n u
  let t : ℝ := j + 2
  let N : ℝ := n
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = j + 2 := by dsimp [j]; omega
  have hN : 2 * (v : ℕ) + (j + 2) = (n : ℕ) := by dsimp [j]; omega
  have hNr : (2 : ℝ) * (v : ℕ) + ((j : ℝ) + 2) = N := by dsimp only [N]; exact_mod_cast hN
  have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htn : t ≤ N := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) v.val]
  let a : ℝ := spinSectorDimension (v.val + 1) j
  let b : ℝ := spinSectorDimension v.val (j + 2)
  have hp := spinProposal_balance v.val j
  change a * spinUpProposal (v.val + 1) j = b * spinDownProposal v.val (j + 2) at hp
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
  have hel : a * ((N + 2 - t) * (t + 1) ^ 2) = b * ((N + 2 + t) * (t - 1) ^ 2) := by
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp at hp
    rw [← hNr]
    dsimp only [t]
    linear_combination 2 * hp
  have hA : 0 < N + 2 - t := by linarith
  have hB : 0 < N + 2 + t := by linarith
  have hC : 0 < t + 1 := by linarith
  have hD : 0 < t - 1 := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast spinSectorDimension_pos _ _
  have hb : 0 < b := by dsimp [b]; exact_mod_cast spinSectorDimension_pos _ _
  have hlog := congrArg Real.log hel
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hz : 0 < ∑ i, spinGibbsWeight n β i :=
    Finset.sum_pos (fun i _ => spinGibbsWeight_pos n β i) Finset.univ_nonempty
  have hw := workingEnergy_spin_step n j
  unfold spinProbability
  rw [Real.log_div (spinGibbsWeight_pos n β v).ne' hz.ne',
    Real.log_div (spinGibbsWeight_pos n β u).ne' hz.ne']
  unfold spinGibbsWeight
  rw [hj, hu]
  change Real.log (b * Real.exp (-β * workingEnergy n (((j + 2 : ℕ) : ℝ) / 2))) - _ -
    (Real.log (a * Real.exp (-β * workingEnergy n ((j : ℝ) / 2))) - _) = spinLogRatio N β t
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  simp only [Nat.cast_add, Nat.cast_ofNat] at *
  unfold spinLogRatio
  have hmul : -β * workingEnergy n (((j : ℝ) + 2) / 2) + β * workingEnergy n ((j : ℝ) / 2) =
      β * t / N := by
    dsimp only [t, N]
    linear_combination -β * hw
  linarith only [hlog, hmul]
theorem spinLogRatio_step_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t + 2 ≤ n) :
    spinLogRatio n β (t + 2) ≤ spinLogRatio n β t +
      2 * ((β - 2) / n - 1 / (n * Real.sqrt n)) := by
  have hh (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
    hasDerivAt_spinLogRatio (β := β) (by linarith : 0 < n)
      (ht.trans_le hy.1) (hy.2.trans htn)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
    (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hh y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
  have hle := deriv_spinLogRatio_le (β := β) hn (ht.trans hc.1) (hc.2.le.trans htn)
  rw [he, show t + 2 - t = 2 by ring] at hle
  linarith only [hle]
theorem spinProbability_log_second_difference (n : ℕ+) (hn : 16 ≤ (n : ℕ)) (β : ℝ)
    (a b c : SpinLevel n) (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    Real.log (spinProbability n β c) - Real.log (spinProbability n β b) ≤
      Real.log (spinProbability n β b) - Real.log (spinProbability n β a) +
        2 * ((β - 2) / n - 1 / ((n : ℝ) * Real.sqrt n)) := by
  have ha := twiceSectorSpin_add n a
  have hb := twiceSectorSpin_add n b
  have hc := twiceSectorSpin_add n c
  have h₁ : twiceSectorSpin n b = twiceSectorSpin n c + 2 := by omega
  have h₂ : twiceSectorSpin n c + 2 + 2 ≤ (n : ℕ) := by omega
  have h₃ : (1 : ℝ) < (twiceSectorSpin n c : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n c)]
  have h := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) h₃
    (by exact_mod_cast h₂)
  have hr := log_spinProbability_sub_log n β a b hab
  rw [h₁, Nat.cast_add, Nat.cast_ofNat] at hr
  linarith only [hr, log_spinProbability_sub_log n β b c hbc, h]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
open scoped Topology ContDiff
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)
theorem continuous_spinFreeEnergy (β : ℝ) : Continuous (spinFreeEnergy β) := by
  unfold spinFreeEnergy
  fun_prop
private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring
private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]
private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
theorem spinFreeEnergy_slope_trial {β : ℝ} (hβ : 0 < β) :
    0 < deriv (spinFreeEnergy β) (1 - Real.exp (-β)) := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  have hx : 1 - Real.exp (-β) ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  rw [(spinFreeEnergy_deriv_log β hx).deriv]
  rw [show 1 - (1 - Real.exp (-β)) = Real.exp (-β) by ring, Real.log_exp]
  have hl : 0 < Real.log (1 + (1 - Real.exp (-β))) := Real.log_pos (by linarith)
  nlinarith [mul_pos hβ hp]
private theorem spinFreeEnergy_low_temperature_data {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      (deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x) ∧
        (∃ a ∈ Ioo (0 : ℝ) 1, deriv (spinFreeEnergy β) a < 0 ∧
          0 < iteratedDeriv 2 (spinFreeEnergy β) a) ∧ Real.sqrt (1 - 2 / β) < m ∧
          ∀ x ∈ Ioo 0 m, deriv (spinFreeEnergy β) x < 0 := by
  let t := Real.sqrt (1 - 2 / β)
  let r := 1 - Real.exp (-β)
  let f := spinFreeEnergy β
  have hβp : 0 < β := by linarith
  have ha : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ha.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : t ∈ Ico 0 1 := ⟨ht0.le, ht1⟩
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hd_eq {x : ℝ} : deriv (deriv f) x = iteratedDeriv 2 f x := by
    simp [iteratedDeriv_succ]
  have hleft : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht1⟩)
    intro x hx
    rw [interior_Icc] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ⟨hx.1.le, hx.2.trans ht1⟩ ht hx.2
  have hright : StrictMonoOn (deriv f) (Ico t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ht0.le.trans hx.1.le, hx.2⟩ hx.1
  have hDt : deriv f t < 0 := (hleft ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0).trans_eq hD0
  have hDr : 0 < deriv f r := spinFreeEnergy_slope_trial hβp
  have htr : t < r := by
    by_contra! hrt
    have := hleft ⟨le_rfl, ht0.le⟩ ⟨hr0.le, hrt⟩ hr0
    linarith
  have hct : ContinuousOn (deriv f) (Icc t r) :=
    hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2.trans_lt hr1⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc htr.le hct ⟨hDt.le, hDr.le⟩
  have htm : t < m := lt_of_le_of_ne hm.1 (fun h => by rw [← h] at hm0; linarith)
  have hmr : m < r := lt_of_le_of_ne hm.2 (fun h => by rw [h] at hm0; linarith)
  have hm1 := hmr.trans hr1
  have hmp := ht0.trans htm
  have hneg : StrictAntiOn f (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
  have hpos : StrictMonoOn f (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hm0.symm.trans_lt (hright ⟨htm.le, hm1⟩ ⟨(htm.trans hx.1).le, hx.2⟩ hx.1)
  refine ⟨m, ⟨hmp, hmr⟩, ⟨hm0, ?_, ?_⟩, ?_, htm, ?_⟩
  · rw [← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨hmp.le, hm1⟩ htm
  · intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · exact hneg ⟨hx.1, hlt.le⟩ ⟨hmp.le, le_rfl⟩ hlt
    · exact hpos ⟨le_rfl, hm1.le⟩ ⟨hgt.le, hx.2⟩ hgt
  · obtain ⟨a, hta, ham⟩ := exists_between htm
    have ha0 := ht0.trans hta
    have ha1 := ham.trans hm1
    refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
    · exact (hright ⟨hta.le, ha1⟩ ⟨htm.le, hm1⟩ ham).trans_eq hm0
    · rw [← hcurv]
      exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ha0.le, ha1⟩ hta
  · intro x hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
private theorem spinFreeEnergy_slope_on_left {β a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : deriv (spinFreeEnergy β) a < 0) :
    ∃ d > 0, ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  have hcon : ConvexOn ℝ (Ico 0 1) (deriv (spinFreeEnergy β)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (spinFreeEnergy_deriv_continuousOn β)
    · intro y hy
      rw [interior_Ico] at hy
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ico]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn.mono Ioo_subset_Ico_self
  have hzero : deriv (spinFreeEnergy β) 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  refine ⟨-deriv (spinFreeEnergy β) a / a, div_pos (neg_pos.mpr hs) ha.1, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hzero]
  have hh := hcon.secant_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1, hy.2.trans_lt ha.2⟩
    ⟨ha.1.le, ha.2⟩ hy0.ne' ha.1.ne' hy.2
  rw [hzero, sub_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hy0] at hh
  simpa [neg_div] using hh
theorem exists_spinFreeEnergy_drift_cut {β : ℝ} (hβ : 2 < β) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ d > 0, 0 < iteratedDeriv 2 (spinFreeEnergy β) a ∧
      ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨_, _, _, ⟨a, ha, hs, hc⟩, _⟩ := spinFreeEnergy_low_temperature_data hβ
  obtain ⟨d, hd, h⟩ := spinFreeEnergy_slope_on_left ha hs
  exact ⟨a, ha, d, hd, hc, h⟩
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
theorem spinLogRatio_left {β n a d t : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) (ht : 1 < t)
    (ha : a < 1) (hd : 0 < d) (hcut : t / (n + 2) ≤ a)
    (hdrift : ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y) :
    min d 1 / Real.sqrt n ≤ spinLogRatio n β t := by
  let x := t / (n + 2)
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n + 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := div_pos ht0 hn2
  have hx1 : x < 1 := hcut.trans_lt ha
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have htn : t < n + 2 := (div_lt_one hn2).mp hx1
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have hx : x ∈ Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hform : 2 * Real.artanh x = Real.log (n + 2 + t) - Real.log (n + 2 - t) := by
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
    have he : (1 + x) / (1 - x) = (n + 2 + t) / (n + 2 - t) := by
      dsimp [x]
      field_simp
    rw [he, Real.log_div hp.ne' hm.ne']
    ring
  have hphys := hdrift x ⟨hx0.le, hcut⟩
  rw [deriv_spinFreeEnergy β hx] at hphys
  have htemp : β * x ≤ β * t / n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht0.le hn0 (by linarith)) hβ
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos htp htm)
  rw [Real.log_div htp.ne' htm.ne', inv_div] at hlog
  have hpoly : 2 / t ≤ 2 * (Real.log (t + 1) - Real.log (t - 1)) := by
    have hq : 1 / t ≤ 1 - (t - 1) / (t + 1) := by
      field_simp
      linarith
    linear_combination 2 * hq + 2 * hlog
  have hlarge : d * t / n ≤ 2 * d * x := by
    dsimp only [x]
    field_simp
    linarith only [hn]
  have hu : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  have hscale : min d 1 / Real.sqrt n ≤ d * t / n + 2 / t := by
    rcases le_or_gt t (Real.sqrt n) with h | h
    · have hh : min d 1 / Real.sqrt n ≤ 1 / t :=
        div_le_div₀ (by norm_num) (min_le_right _ _) ht0 h
      linear_combination hh + (div_nonneg (mul_nonneg hd.le ht0.le) hn0.le) +
        (div_nonneg zero_le_one ht0.le)
    · have hh : min d 1 / Real.sqrt n ≤ d * t / n := by
        calc
          _ ≤ d / Real.sqrt n := div_le_div_of_nonneg_right (min_le_left _ _) hu.le
          _ = d * Real.sqrt n / n := by field_simp; nlinarith only [hsq]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hd.le) hn0.le
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
  unfold spinLogRatio
  linarith only [hscale, hlarge, hpoly, hphys, hform, htemp]
private theorem spinLogRatio_right_deriv {β n a t H : ℝ} (hn : 2 ≤ n)
    (ht : 1 < t) (htn : t ≤ n) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hcut : a ≤ t / (n + 2)) (hH : 0 < H) (hdef : β + H = 2 / (1 - a ^ 2))
    (hsize : 4 * β ≤ H * n) : deriv (spinLogRatio n β) t ≤ -H / (4 * n) := by
  have hn0 : 0 < n := by linarith
  let A := n + 2
  have hA : 0 < A := by dsimp [A]; linarith
  have htA : t < A := by dsimp [A]; linarith
  have ht0 : 0 < t := by linarith
  have hgap : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1 + a by linarith [ha.1])]
  have hmat : 0 < A ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htA) (add_pos hA ht0)]
  have hc : a * A ≤ t := (le_div_iff₀ hA).mp hcut
  have hmain : (β + H) / A ≤ 2 * A / (A ^ 2 - t ^ 2) := by
    rw [hdef, div_div, div_le_div_iff₀ (mul_pos hgap hA) hmat]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.1.le hA.le) hc 2]
  have hd : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have hbase : β / n - (β + H) / A ≤ -H / (4 * n) := by
    field_simp
    dsimp only [A]
    nlinarith only [hsize, mul_nonneg hH.le (sub_nonneg.mpr hn)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * A / (A ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  linarith only [hbase, hmain, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd.le]
theorem exists_low_temperature_logRatio_drift {β : ℝ} (hβ : 2 < β) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  obtain ⟨a, ha, d, hd, hcurv, hdrift⟩ := exists_spinFreeEnergy_drift_cut hβ
  have hβp : 0 < β := by linarith
  let H := 2 / (1 - a ^ 2) - β
  have hH : 0 < H := by
    dsimp [H]
    rw [deriv2_spinFreeEnergy β ⟨by linarith [ha.1], ha.2⟩] at hcurv
    linear_combination 2 * hcurv
  have hdef : β + H = 2 / (1 - a ^ 2) := by dsimp [H]; ring
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * β / H)
  let c := min (min d 1) (H / 2)
  have hc : 0 < c := lt_min (lt_min hd zero_lt_one) (by positivity)
  refine ⟨c, hc, max 2 K, ?_⟩
  intro n hn t ht htn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsize : 4 * β ≤ H * n := by
    have h := (div_le_iff₀ hH).mp (hK.trans hKn)
    linarith only [h]
  have hn0 : 0 < (n : ℝ) := by linarith
  by_cases hcut : t / (n + 2 : ℝ) ≤ a
  · exact Or.inl ((div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (spinLogRatio_left hβp.le hn2 ht ha.2 hd hcut hdrift))
  · right
    have hda (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
      hasDerivAt_spinLogRatio (β := β) hn0 (ht.trans_le hy.1) (hy.2.trans htn)
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
      (fun z hz => (hda z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hda z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
    have hyc : a ≤ y / (n + 2 : ℝ) := (le_of_not_ge hcut).trans
      (div_le_div_of_nonneg_right hy.1.le (by positivity))
    have hle := spinLogRatio_right_deriv hn2 (ht.trans hy.1) (hy.2.le.trans htn)
      ha hyc hH hdef hsize
    rw [he, show t + 2 - t = 2 by ring] at hle
    have hch : c / (n : ℝ) ≤ (H / 2) / n :=
      div_le_div_of_nonneg_right (min_le_right _ _) hn0.le
    have hh : 2 * (-H / (4 * n)) = -((H / 2) / (n : ℝ)) := by ring
    linarith only [hle, hch, hh]
private theorem exists_noncritical_logRatio_drift {β : ℝ} (hβ : β ≠ 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  rcases lt_or_gt_of_ne hβ with h | h
  · refine ⟨2 * (2 - β), by linarith, 16, fun n hn t ht htn => Or.inr ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hh := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) ht htn
    have hz : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    linear_combination hh + 2 * hz
  · exact exists_low_temperature_logRatio_drift h
noncomputable def spinCDFWidth (n : ℕ+) (β A : ℝ) : ℝ :=
  A * (n : ℝ) ^ (if β = 2 then 3 / 4 else 1 / 2 : ℝ)
theorem exists_spinProbability_drift (β : ℝ) :
    ∃ A > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      let W := spinCDFWidth n β A
      1 ≤ W ∧ ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
        1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
        Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
          Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2 := by
  by_cases hb : β = 2
  · subst β
    refine ⟨1, zero_lt_one, 16, fun n hn => ?_⟩
    let w := (n : ℝ) ^ (3 / 4 : ℝ)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    have he : spinCDFWidth n 2 1 = w := by simp [spinCDFWidth, w]
    have hsq : w ^ 2 = (n : ℝ) * Real.sqrt n := by
      dsimp only [w]
      rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne']
      ring
    rw [he]
    refine ⟨Real.one_le_rpow hn1 (by norm_num), fun v u z hv hu => Or.inr ?_⟩
    have h := spinProbability_log_second_difference n hn 2 z u v hu hv
    have hpos : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    rw [hsq]
    linear_combination h + hpos
  · obtain ⟨c, hc, N, hdrift⟩ := exists_noncritical_logRatio_drift hb
    let A := max 1 (1 / c)
    have hA : 1 ≤ A := le_max_left _ _
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hAc : 1 ≤ c * A := by
      have := (div_le_iff₀ hc).mp (le_max_right 1 (1 / c))
      linarith only [this]
    have hAc2 : 1 ≤ c * A ^ 2 := by
      have hm : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hA)]
      exact hAc.trans (mul_le_mul_of_nonneg_left hm hc.le)
    refine ⟨A, hA0, N, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    let u := Real.sqrt (n : ℝ)
    have hu : 0 < u := Real.sqrt_pos.mpr hn0
    have hu1 : 1 ≤ u := (Real.one_le_sqrt).mpr hn1
    have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
    have he : spinCDFWidth n β A = A * u := by simp [spinCDFWidth, hb, u, Real.sqrt_eq_rpow]
    rw [he]
    refine ⟨one_le_mul_of_one_le_of_one_le hA hu1, fun v y z hv hy => ?_⟩
    have hvn := twiceSectorSpin_add n v
    have hyn := twiceSectorSpin_add n y
    have hzn := twiceSectorSpin_add n z
    let t : ℝ := twiceSectorSpin n v + 2
    have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n v)]
    have htn : t + 2 ≤ n := by
      dsimp only [t]
      exact_mod_cast (show twiceSectorSpin n v + 2 + 2 ≤ (n : ℕ) by omega)
    have hj : twiceSectorSpin n y = twiceSectorSpin n v + 2 := by omega
    have hlog₁ := log_spinProbability_sub_log n β y v hv
    have hlog₂ := log_spinProbability_sub_log n β z y hy
    rw [hj, Nat.cast_add, Nat.cast_ofNat] at hlog₂
    rcases hdrift n hn t ht htn with hl | hr
    · left
      rw [hlog₁]
      refine le_trans ?_ hl
      change 1 / (A * u) ≤ c / u
      field_simp
      linarith only [hAc]
    · right
      rw [hlog₁, hlog₂]
      apply le_trans hr
      have hs : 1 / (A * u) ^ 2 ≤ c / n := by
        rw [mul_pow, hsq]
        field_simp
        linarith only [hAc2]
      linarith only [hs]
end
end Papers.arxiv_2607_21798
end
section
section
namespace PaperLib
open Finset Real
private theorem sum_range_le_of_eventual_ratio {f : ℕ → ℝ} {n A : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hf : ∀ k ≤ n, 0 ≤ f k) (hmono : ∀ k < n, f (k + 1) ≤ f k)
    (hratio : ∀ k < n, A ≤ k → (W + 1) * f (k + 1) ≤ W * f k) :
    ∑ k ∈ range (n + 1), f k ≤ (W + 1 + A) * f 0 := by
  suffices bound : ∀ r k : ℕ, k + r ≤ n →
      ∑ j ∈ range (r + 1), f (k + j) ≤ (W + 1 + (↑(A - k) : ℝ)) * f k by
    simpa using bound n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [Nat.zero_add, sum_range_one, Nat.add_zero]
    have hfk := hf k (by omega)
    have hA : (0 : ℝ) ≤ ↑(A - k) := by positivity
    nlinarith [mul_nonneg hfk (add_nonneg hW hA)]
  | succ r ih =>
    intro k hk
    rw [sum_range_succ' _ (r + 1)]
    simp only [Nat.add_zero, ← Nat.add_assoc]
    have hb := ih (k + 1) (by omega)
    simp only [Nat.add_right_comm k 1] at hb
    apply (add_le_add_left hb (f k)).trans
    by_cases hAk : A ≤ k
    · simp only [Nat.sub_eq_zero_of_le hAk,
        Nat.sub_eq_zero_of_le (show A ≤ k + 1 by omega), Nat.cast_zero, add_zero]
      linarith [hratio k (by omega) hAk]
    · have hdiff : A - k = (A - (k + 1)) + 1 := by omega
      rw [hdiff, Nat.cast_add, Nat.cast_one]
      have hc : 0 ≤ W + 1 + (↑(A - (k + 1)) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hmono k (by omega)) hc]
private theorem sum_range_le_of_log_decay {f : ℕ → ℝ} {n : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hf : ∀ k ≤ n, 0 < f k)
    (hstart : 0 < n → 0 ≤ log (f 0) - log (f 1))
    (hstep : ∀ k, k + 1 < n → 0 ≤ log (f k) - log (f (k + 1)) →
      1 / W ≤ log (f (k + 1)) - log (f (k + 2)) ∨
      log (f k) - log (f (k + 1)) + 1 / W ^ 2 ≤ log (f (k + 1)) - log (f (k + 2))) :
    ∑ k ∈ range (n + 1), f k ≤ 4 * W * f 0 := by
  have hWp : 0 < W := by linarith
  let d (k : ℕ) := log (f k) - log (f (k + 1))
  have hd (k) (hk : k < n) : 1 / W ≤ d k ∨ (k : ℝ) / W ^ 2 ≤ d k := by
    induction k with
    | zero => exact Or.inr (by simpa [d] using hstart hk)
    | succ k ih =>
      obtain ha | ha := ih (by omega)
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · exact Or.inl (by dsimp [d] at *; linarith [show 0 ≤ 1 / W ^ 2 by positivity])
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · right
          rw [Nat.cast_succ, add_div]
          exact (add_le_add_left ha _).trans hb
  have hnonneg (k) (hk : k < n) : 0 ≤ d k := by
    obtain ha | ha := hd k hk <;> exact le_trans (by positivity) ha
  have hmono (k) (hk : k < n) : f (k + 1) ≤ f k :=
    (Real.log_le_log_iff (hf _ (by omega)) (hf _ (by omega))).mp (sub_nonneg.mp (hnonneg k hk))
  have hratio (k) (hk : k < n) (hA : ⌈W⌉₊ ≤ k) : (W + 1) * f (k + 1) ≤ W * f k := by
    have hWk : W ≤ k := (Nat.le_ceil W).trans (by exact_mod_cast hA)
    have hrate : 1 / W ≤ d k := by
      obtain ha | ha := hd k hk
      · exact ha
      · apply le_trans _ ha
        apply (le_div_iff₀ (by positivity : 0 < W ^ 2)).2
        rwa [pow_two, ← mul_assoc, one_div_mul_cancel hWp.ne', one_mul]
    have hr := (Real.add_one_le_exp (d k))
    have he : Real.exp (d k) = f k / f (k + 1) := by
      dsimp [d]
      rw [← Real.log_div (hf _ (by omega)).ne' (hf _ (by omega)).ne',
        Real.exp_log (div_pos (hf _ (by omega)) (hf _ (by omega)))]
    rw [he] at hr
    have hb := (le_div_iff₀ (hf (k + 1) (by omega))).mp ((add_le_add_left hrate 1).trans hr)
    have hc := mul_le_mul_of_nonneg_left hb hWp.le
    calc
      (W + 1) * f (k + 1) = W * ((1 / W + 1) * f (k + 1)) := by
        rw [← mul_assoc, mul_add, mul_one_div_cancel hWp.ne', mul_one, add_comm]
      _ ≤ W * f k := hc
  apply (sum_range_le_of_eventual_ratio hWp.le (fun k hk ↦ (hf k hk).le) hmono hratio).trans
  apply mul_le_mul_of_nonneg_right _ (hf 0 (by omega)).le
  linarith [Nat.ceil_lt_add_one hWp.le]
theorem min_sum_Icc_le_of_logSlope_drop {w : ℕ → ℝ} {m N : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hm : m ≤ N) (hw : ∀ i ≤ N, 0 < w i)
    (hdrop : ∀ i, i + 1 < N →
      1 / W ≤ log (w (i + 1)) - log (w i) ∨
      log (w (i + 2)) - log (w (i + 1)) ≤ log (w (i + 1)) - log (w i) - 1 / W ^ 2) :
    min (∑ i ∈ Icc 0 m, w i) (∑ i ∈ Icc m N, w i) ≤ 4 * W * w m := by
  have hWp : 0 < W := by linarith
  by_cases hmN : m = N
  · subst N
    apply (min_le_right ..).trans
    simp only [Icc_self, sum_singleton]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * W - 1) (hw m (by omega)).le]
  by_cases hdir : log (w (m + 1)) ≤ log (w m)
  · apply (min_le_right ..).trans
    have hr := sum_range_le_of_log_decay (f := fun k ↦ w (m + k)) (n := N - m) hW
      (fun k hk ↦ hw _ (by omega)) (fun _ ↦ by simpa using sub_nonneg.mpr hdir) (by
        intro k hk hs
        right
        obtain h | h := hdrop (m + k) (by omega)
        · exfalso
          simp only [Nat.add_assoc] at h
          linarith [show 0 < 1 / W by positivity]
        · simp only [Nat.add_assoc] at h
          linarith)
    have he : Icc m N = Ico m (N + 1) := by ext k; simp
    rw [he, sum_Ico_eq_sum_range, show N + 1 - m = N - m + 1 by omega]
    simpa using hr
  · apply (min_le_left ..).trans
    have hl := sum_range_le_of_log_decay (f := fun k ↦ w (m - k)) (n := m) hW
      (fun k _ ↦ hw _ (by omega)) (by
        intro hpos
        obtain h | h := hdrop (m - 1) (by omega)
        all_goals rw [show m - 1 + 1 = m by omega] at h
        · simp only [Nat.sub_zero]
          linarith [show 0 < 1 / W by positivity]
        · rw [show m - 1 + 2 = m + 1 by omega] at h
          simp only [Nat.sub_zero]
          linarith [show 0 ≤ 1 / W ^ 2 by positivity]) (by
        intro k hk _
        obtain h | h := hdrop (m - (k + 2)) (by omega)
        all_goals rw [show m - (k + 2) + 1 = m - (k + 1) by omega] at h
        · exact Or.inl h
        · rw [show m - (k + 2) + 2 = m - k by omega] at h
          exact Or.inr (by linarith))
    rw [← Nat.range_succ_eq_Icc_zero, ← sum_range_reflect w]
    simpa using hl
end PaperLib
end
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
theorem spinProbability_pos (n : ℕ+) (β : ℝ) (m : SpinLevel n) : 0 < spinProbability n β m :=
  div_pos (spinGibbsWeight_pos n β m)
    (sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) univ_nonempty)
def spinLevelFromBottom (n : ℕ+) (i : ℕ) : SpinLevel n :=
  ⟨(n : ℕ) / 2 - i, by omega⟩
private theorem spinCDF_of_drift {n : ℕ+} {β W : ℝ} (hW : 1 ≤ W)
    (hd : ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
      1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
      Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
        Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2)
    (m : SpinLevel n) :
    min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
      4 * W * spinProbability n β m := by
  let N := (n : ℕ) / 2
  let j := N - m.val
  let w := fun i ↦ spinProbability n β (spinLevelFromBottom n i)
  have hm : m.val ≤ N := Nat.le_of_lt_succ m.isLt
  have h := PaperLib.min_sum_Icc_le_of_logSlope_drop (w := w) (N := N) hW
    (show j ≤ N from Nat.sub_le ..) (fun i _ ↦ spinProbability_pos ..) (by
      intro i hi
      apply hd
      all_goals dsimp [spinLevelFromBottom, N] at *; omega)
  have hleft : (∑ i ∈ Icc 0 j, w i) = ∑ u ∈ Ici m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      simp only [mem_Icc] at hi
      apply mem_Ici.mpr
      change m.val ≤ N - i
      dsimp [j] at hi
      omega
    · intro u hu
      replace hu := mem_Ici.mp hu
      change m.val ≤ u.val at hu
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le_sub_left hu _⟩
    · intro i hi
      change N - (N - i) = i
      have := (mem_Icc.mp hi).2
      dsimp [j] at this
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hright : (∑ i ∈ Icc j N, w i) = ∑ u ∈ Iic m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      apply mem_Iic.mpr
      change N - i ≤ m.val
      have hh := (mem_Icc.mp hi).1
      dsimp [j] at hh
      omega
    · intro u hu
      replace hu := mem_Iic.mp hu
      change u.val ≤ m.val at hu
      exact mem_Icc.mpr ⟨Nat.sub_le_sub_left hu _, Nat.sub_le ..⟩
    · intro i hi
      change N - (N - i) = i
      have hh := (mem_Icc.mp hi).2
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hm' : spinLevelFromBottom n j = m := by
    apply Fin.ext
    change N - (N - m.val) = m.val
    omega
  rw [hleft, hright] at h
  simpa only [w, hm'] using h
theorem spinProbability_cumulative_bound (β : ℝ) :
    ∃ C > 0, ∀ (n : ℕ+) (m : SpinLevel n),
      min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
        spinCDFWidth n β C * spinProbability n β m := by
  obtain ⟨A, hA, N, hd⟩ := exists_spinProbability_drift β
  let B (n : ℕ+) := ∑ u, 1 / spinProbability n β u
  have hB n : 0 ≤ B n := sum_nonneg fun _ _ ↦ (one_div_pos.mpr (spinProbability_pos ..)).le
  let S := ∑ k ∈ range N, B k.succPNat
  let C := 4 * A + S
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ hB _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n m ↦ ?_⟩
  let p := spinProbability n β
  have hp := spinProbability_pos n β m
  let r : ℝ := if β = 2 then 3 / 4 else 1 / 2
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hr : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow hn₁ (by dsimp [r]; split <;> norm_num)
  by_cases hn : N ≤ (n : ℕ)
  · obtain ⟨hw, hdrop⟩ := hd n hn
    refine (spinCDF_of_drift hw hdrop m).trans ?_
    apply mul_le_mul_of_nonneg_right _ hp.le
    change 4 * (A * (n : ℝ) ^ r) ≤ C * (n : ℝ) ^ r
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (by positivity)
  · have hni := n.natPred_add_one
    have hk : n.natPred ∈ range N := mem_range.mpr (by omega)
    have hb := single_le_sum (fun k (_ : k ∈ range N) ↦ hB k.succPNat) hk
    rw [PNat.succPNat_natPred] at hb
    have hm := single_le_sum (fun u (_ : u ∈ univ) ↦
      (one_div_pos.mpr (spinProbability_pos n β u)).le) (mem_univ m)
    have hmc : 1 / (p m) ≤ C := by change _ ≤ B n at hm; dsimp [C]; linarith only [hm, hb, hA]
    have htot : (∑ u ∈ Ici m, p u) ≤ 1 := by
      rw [← spinProbability_sum n β]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (spinProbability_pos ..).le)
    refine (min_le_left ..).trans (htot.trans ?_)
    change 1 ≤ (C * (n : ℝ) ^ r) * p m
    exact ((div_le_iff₀ hp).mp hmc).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hr) hp.le)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinOrdinalValue (n : ℕ+) (i : ℕ) : ℝ :=
  i + ((n : ℕ) % 2 : ℕ) / (2 : ℝ)
noncomputable def spinOrdinalMass (n : ℕ+) (β : ℝ) (i : ℕ) : ℝ :=
  spinProbability n β (spinLevelFromBottom n i)
theorem spinOrdinalValue_eq (n : ℕ+) {i : ℕ} (hi : i ≤ (n : ℕ) / 2) :
    spinOrdinalValue n i = (twiceSectorSpin n (spinLevelFromBottom n i) : ℝ) / 2 := by
  have h : twiceSectorSpin n (spinLevelFromBottom n i) = 2 * i + (n : ℕ) % 2 := by
    have h := twiceSectorSpin_add n (spinLevelFromBottom n i)
    change 2 * ((n : ℕ) / 2 - i) + _ = _ at h
    omega
  rw [h, spinOrdinalValue]
  push_cast
  ring
theorem spinOrdinalMass_pos (n : ℕ+) (β : ℝ) (i : ℕ) : 0 < spinOrdinalMass n β i :=
  spinProbability_pos ..
end
end Papers.arxiv_2607_21798
end
section
namespace PhaseDiagram
open Papers.arxiv_2607_21798
theorem critical_ratio_drift {N s : ℝ} (hs : 0 < s) (hmax : 2*s < N) :
    spinLogRatio N 2 (2*s+2) ≤ 4/N + 2/s - (16/3) * (s/N)^3 := by
  let x := 2*s/N
  have hN : 0 < N := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one hN).mpr hmax
  have hp : 0 < N+2*s := by linarith
  have hm : 0 < N-2*s := by linarith
  have hh : (1+x)/(1-x) = (N+2*s)/(N-2*s) := by
    dsimp [x]; field_simp
  have hl := Real.sum_range_le_log_div hx hx1 2
  rw [hh,Real.log_div hp.ne' hm.ne'] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hlarge := Real.log_le_log hp (show N+2*s ≤ N+2*s+4 by linarith)
  have hsmall := Real.log_le_sub_one_of_pos
    (div_pos (show 0 < 2*s+3 by linarith) (show 0 < 2*s+1 by linarith))
  rw [Real.log_div (by positivity) (by positivity)] at hsmall
  have hsimp : (2*s+3)/(2*s+1)-1 = 2/(2*s+1) := by field_simp; ring
  rw [hsimp] at hsmall
  have hfrac : 2/(2*s+1) ≤ 1/s := by
    rw [div_le_div_iff₀ (by positivity) hs]; linarith
  unfold spinLogRatio
  rw [show N+2-(2*s+2)=N-2*s by ring,show N+2+(2*s+2)=N+2*s+4 by ring,
    show 2*s+2+1=2*s+3 by ring,show 2*s+2-1=2*s+1 by ring]
  dsimp [x] at hl
  linear_combination 2*hl + 2*hsmall + 2*hfrac + hlarge
theorem critical_ratio_after_cut {N d s : ℝ} (hd : 0 < d) (hscale : N^3 ≤ d^4)
    (hcut : 2*d ≤ s) (hmax : 2*s < N) :
    spinLogRatio N 2 (2*s+2) ≤ -2/d := by
  have hs : 0 < s := by linarith
  have hN : 0 < N := by linarith
  have h₁ : 4/N ≤ 4/d := div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  have h₂ : 2/s ≤ 2/d := div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  have hc : (2*d)^3 ≤ s^3 := pow_le_pow_left₀ (by positivity) hcut _
  have h₃ : 8/d ≤ (s/N)^3 := by
    rw [div_pow, div_le_div_iff₀ hd (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc hd.le, hscale]
  linarith [critical_ratio_drift hs hmax, div_pos (by norm_num : (0:ℝ)<1) hd,
    show (0:ℝ) ≤ (s/N)^3 by positivity,
    show 4/N ≤ 4/d from h₁, h₂, h₃,
    show 4/d + 2/d - (16/3:ℝ)*(8/d) ≤ -2/d by
      field_simp; norm_num]
theorem critical_block_mass (n : ℕ+) {d i : ℕ} (hd : 1 ≤ d)
    (hscale : (n:ℝ)^3 ≤ (d:ℝ)^4) (hi : 8*d ≤ i) (hiN : i+d ≤ (n:ℕ)/2) :
    spinOrdinalMass n 2 (i+d) ≤ spinOrdinalMass n 2 i / 4 := by
  let p := spinOrdinalMass n 2
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have step (k : ℕ) (hk : i ≤ k) (hkN : k < (n:ℕ)/2) :
      Real.log (p (k+1)) - Real.log (p k) ≤ -2/(d:ℝ) := by
    let s := spinOrdinalValue n k
    have hkR : 2*(d:ℝ) ≤ k := by exact_mod_cast (show 2*d ≤ k by omega)
    have hcut : 2*(d:ℝ) ≤ s := by
      change _ ≤ (k:ℝ)+_
      linarith [show (0:ℝ) ≤ (((n:ℕ)%2:ℕ):ℝ)/2 by positivity]
    have hj := twiceSectorSpin_add n (spinLevelFromBottom n k)
    change 2*((n:ℕ)/2-k) + _ = _ at hj
    have hval := spinOrdinalValue_eq n hkN.le
    have hmax : 2*s < (n:ℝ) := by
      dsimp only [s]
      rw [hval]
      have hlt : twiceSectorSpin n (spinLevelFromBottom n k) < (n:ℕ) := by omega
      linarith [show ((twiceSectorSpin n (spinLevelFromBottom n k)):ℝ)<n by exact_mod_cast hlt]
    have hr := log_spinProbability_sub_log n 2 (spinLevelFromBottom n (k+1))
      (spinLevelFromBottom n k) (by dsimp [spinLevelFromBottom]; omega)
    have hlabel : ((twiceSectorSpin n (spinLevelFromBottom n k)):ℝ) = 2*s := by
      dsimp only [s]; rw [hval]; ring
    rw [hlabel] at hr
    exact hr.trans_le (critical_ratio_after_cut hdR hscale hcut hmax)
  have many (j : ℕ) (hj : j ≤ d) :
      Real.log (p (i+j)) ≤ Real.log (p i) + (j:ℝ)*(-2/(d:ℝ)) := by
    induction j with
    | zero => simp
    | succ k ih =>
      have h := step (i+k) (by omega) (by omega)
      simp only [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
      linarith [ih (by omega)]
  have h := many d le_rfl
  rw [show (d:ℝ)*(-2/(d:ℝ)) = -2 by field_simp] at h
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (Real.log_le_log_iff (spinOrdinalMass_pos ..) (div_pos (spinOrdinalMass_pos ..) (by norm_num))).mp
  rw [Real.log_div (spinOrdinalMass_pos ..).ne' (by norm_num)]
  change Real.log (p (i+d)) ≤ Real.log (p i) - _
  linarith
end PhaseDiagram
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def spinCasimirMoment (n : ℕ+) (β : ℝ) : ℝ :=
  ∑ u : SpinLevel n, spinProbability n β u *
    ((twiceSectorSpin n u : ℝ) / 2 * ((twiceSectorSpin n u : ℝ) / 2 + 1))
end
end Papers.arxiv_2607_21798
end
section
namespace PhaseDiagram
open Finset Papers.arxiv_2607_21798
private theorem phase_CriticalCasimirUpper_sum_spinLevelFromBottom (n : ℕ+) (f : SpinLevel n → ℝ) :
    ∑ i ∈ range ((n : ℕ) / 2 + 1), f (spinLevelFromBottom n i) = ∑ u, f u := by
  apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ (n : ℕ) / 2 - u.val)
  · simp
  · intro u _
    exact mem_range.mpr (by omega)
  · intro i hi
    have := mem_range.mp hi
    change (n : ℕ) / 2 - ((n : ℕ) / 2 - i) = i
    omega
  · intro u _
    apply Fin.ext
    have := u.isLt
    change (n : ℕ) / 2 - ((n : ℕ) / 2 - u.val) = u.val
    omega
  · intro i _
    rfl
theorem critical_moment_upper (n : ℕ+) :
    spinCasimirMoment n 2 ≤ 2400 * (n:ℝ)^(3/2:ℝ) := by
  let u := (n:ℝ)^(3/4:ℝ)
  let d := ⌈u⌉₊
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast n.pos
  have hu : 1 ≤ u := Real.one_le_rpow hn (by norm_num)
  have hud : u ≤ d := Nat.le_ceil u
  have hd : 1 ≤ d := by exact_mod_cast (hu.trans hud)
  have hdu : (d:ℝ) ≤ 2*u := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ u)
    change (⌈u⌉₊:ℝ) ≤ _
    linarith
  have hu4 : u^4 = (n:ℝ)^3 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu2 : u^2 = (n:ℝ)^(3/2:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  let a := (((n:ℕ)%2:ℕ):ℝ)/2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by
    have h : (n:ℕ)%2 ≤ 1 := by omega
    dsimp [a]; linarith [show (((n:ℕ)%2:ℕ):ℝ) ≤ 1 by exact_mod_cast h]
  have htotal : ∑ i ∈ range ((n:ℕ)/2+1), spinOrdinalMass n 2 i = 1 :=
    (phase_CriticalCasimirUpper_sum_spinLevelFromBottom n (spinProbability n 2)).trans (spinProbability_sum ..)
  have hh := block_second_moment (spinOrdinalMass n 2) ((n:ℕ)/2) d a hd ha ha'
    (fun i _ => (spinOrdinalMass_pos ..).le) htotal
    (fun i => critical_block_mass n hd (hu4 ▸ pow_le_pow_left₀ (by linarith) hud 4))
  have hfull : spinCasimirMoment n 2 ≤ 3 * ∑ i ∈ range ((n:ℕ)/2+1),
      ((i:ℝ)+a)^2 * spinOrdinalMass n 2 i := by
    rw [spinCasimirMoment, ←phase_CriticalCasimirUpper_sum_spinLevelFromBottom, mul_sum]
    apply sum_le_sum
    intro i hi
    have hiN : i ≤ (n:ℕ)/2 := by simpa using hi
    have he := spinOrdinalValue_eq n hiN
    change ((i:ℝ)+a) = _ at he
    rw [← he]
    change spinOrdinalMass n 2 i * _ ≤ _
    have hval : (i:ℝ)+a = 0 ∨ 1/2 ≤ (i:ℝ)+a := by
      by_cases h : i=0
      · subst i
        have ha0 : (n:ℕ)%2=0 ∨ (n:ℕ)%2=1 := by omega
        rcases ha0 with h|h <;> simp [a,h]
      · right
        have : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
        linarith
    rcases hval with h|h
    · simp [h]
    · have := mul_nonneg (spinOrdinalMass_pos n 2 i).le
        (mul_nonneg (by linarith : 0 ≤ (i:ℝ)+a) (by linarith : 0 ≤ 2*((i:ℝ)+a)-1))
      nlinarith
  have hd2 := pow_le_pow_left₀ (by positivity : 0 ≤ (d:ℝ)) hdu 2
  rw [←hu2]
  nlinarith only [hh,hfull,hd2]
end PhaseDiagram
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinCoefficientMass (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ) : ℝ :=
  ∑ u, spinProbability n β u * ‖o u‖ ^ 2
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring
private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]
private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ
private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]
private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]
private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]
private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)
private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring
private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)
private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ
private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl
private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
variable {ι a : Type*} [Fintype ι] [Fintype a]
private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]
private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring
variable [DecidableEq d]
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h
end Papers.arxiv_2607_21798
end
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]
private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i
private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module
private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β
end Papers.arxiv_2607_21798
end
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
lemma commutatorOp_smul_left {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    commutatorOp (c • A) B = c • commutatorOp A B := by
  rw [commutatorOp_def, commutatorOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]
lemma commutatorOp_smul_right {S : Type*} [Monoid S] [DistribMulAction S V]
    [SMulCommClass R S V] [LinearMap.CompatibleSMul V V S R]
    (c : S) (A B : V →ₗ[R] V) :
    commutatorOp A (c • B) = c • commutatorOp A B := by
  rw [commutatorOp_def, commutatorOp_def, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation
end
end
section
section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl
private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]
end SpinLadderAndDot
section Symmetries
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i
lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i
lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl
noncomputable def totalSpinZ (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i
lemma totalSpinZ_def (N : ℕ) : totalSpinZ N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i := by rfl
private lemma commutatorOp_sum_pauli {N : ℕ} (A B C : Fin N → Module.End ℂ (QubitSpace N))
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ i j, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp ((1 / 2 : ℂ) • ∑ i : Fin N, A i) ((1 / 2 : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • ((1 / 2 : ℂ) • ∑ i : Fin N, C i) := by
  apply LinearMap.ext; intro ψ
  have hsum : (∑ i : Fin N, ((∑ j : Fin N, A i (B j ψ)) - ∑ j : Fin N, B j (A i ψ))) =
      ∑ i : Fin N, ((2 : ℂ) * Complex.I) • C i ψ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simpa [commutatorOp_apply] using DFunLike.congr_fun (hsame i) ψ
    · intro j _ hji; simpa [commutatorOp_apply] using DFunLike.congr_fun (hne i j hji.symm) ψ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [commutatorOp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [← smul_sub, ← smul_sub, smul_smul, Finset.sum_comm (f := fun x d ↦ A d (B x ψ)),
    ← Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij
end Symmetries
end XXXSpinChain
end
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation XXXSpinChain
private theorem totalSpin_components (n : ℕ) :
    toEuclideanLin (collectiveSpin n 0) = totalSpinX n ∧
    toEuclideanLin (collectiveSpin n 1) = totalSpinY n ∧
    toEuclideanLin (collectiveSpin n 2) = totalSpinZ n := by
  simp [collectiveSpin, siteSpin, totalSpinX_def, totalSpinY_def, totalSpinZ_def,
    Finset.smul_sum, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
    toEuclideanLin_pauliSiteZ]
theorem collectiveSpin_commutators (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    X * Y - Y * X = Complex.I • Z ∧
    Y * Z - Z * Y = Complex.I • X ∧
    Z * X - X * Z = Complex.I • Y := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := totalSpin_components n
  refine ⟨toEuclideanLin.injective ?_, toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩
  all_goals simp only [map_sub, map_smul, Matrix.toLpLin_mul_same, hx, hy, hz]
  · exact commutatorOp_totalSpinX_totalSpinY n
  · exact commutatorOp_totalSpinY_totalSpinZ n
  · exact commutatorOp_totalSpinZ_totalSpinX n
private theorem site_commutator {n : ℕ} (a b c : Fin 3) (i j : Fin n)
    (h : commutatorOp (toEuclideanLin (sitePauli a i)) (toEuclideanLin (sitePauli b j)) =
      if i = j then ((2 : ℂ) * Complex.I) • toEuclideanLin (sitePauli c i) else 0) :
    siteSpin a i * siteSpin b j - siteSpin b j * siteSpin a i =
      if i = j then Complex.I • siteSpin c i else 0 := by
  apply toEuclideanLin.injective
  rw [map_sub, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  change commutatorOp _ _ = _
  simp only [siteSpin, map_smul, commutatorOp_smul_left, commutatorOp_smul_right, h]
  by_cases he : i = j
  · simp only [he, ite_true, map_smul, smul_smul]
    module
  · simp [he]
theorem siteSpin_commutators_collectiveSpin_z {n : ℕ} (i : Fin n) :
    let Z := collectiveSpin n 2
    siteSpin 0 i * Z - Z * siteSpin 0 i = -Complex.I • siteSpin 1 i ∧
    siteSpin 1 i * Z - Z * siteSpin 1 i = Complex.I • siteSpin 0 i ∧
    siteSpin 2 i * Z - Z * siteSpin 2 i = 0 := by
  dsimp only
  have hx (j : Fin n) :
      siteSpin 2 j * siteSpin 0 i - siteSpin 0 i * siteSpin 2 j =
        if j = i then Complex.I • siteSpin 1 j else 0 := by
    apply site_commutator
    simp only [sitePauli_z, sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteZ,
      toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact commutatorOp_pauliZOp_pauliXOp_same i
    · rw [if_neg h]
      exact commutatorOp_pauliZOp_pauliXOp_of_ne h
  have hy (j : Fin n) :
      siteSpin 1 i * siteSpin 2 j - siteSpin 2 j * siteSpin 1 i =
        if i = j then Complex.I • siteSpin 0 i else 0 := by
    apply site_commutator
    simp only [sitePauli_z, sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteZ,
      toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      exact commutatorOp_pauliYOp_pauliZOp_same i
    · rw [if_neg h]
      exact commutatorOp_pauliYOp_pauliZOp_of_ne h
  have hz (j : Fin n) : siteSpin 2 i * siteSpin 2 j - siteSpin 2 j * siteSpin 2 i = 0 :=
    sub_eq_zero.mpr (siteSpin_commute 2 i j).eq
  simp only [collectiveSpin, Finset.mul_sum, Finset.sum_mul]
  refine ⟨?_, ?_, ?_⟩
  · apply neg_injective
    rw [neg_smul, neg_neg, neg_sub, ← Finset.sum_sub_distrib]
    simp [hx]
  · simp [← Finset.sum_sub_distrib, hy]
  · simp [← Finset.sum_sub_distrib, hz]
private theorem Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem totalSpinSquared_commute_collectiveSpin (n : ℕ) (a : Fin 3) :
    Commute (totalSpinSquared n) (collectiveSpin n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  rw [totalSpinSquared, Fin.sum_univ_three]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((collectiveSpin n 0) ^ 2)]
    exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((collectiveSpin n 2) ^ 2), ← add_assoc]
    exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hzx hyz
theorem workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) :
    Commute (workingHamiltonian n) (collectiveSpin n a) := by
  rw [workingHamiltonian_def]
  exact (totalSpinSquared_commute_collectiveSpin _ a).smul_left _
theorem cfc_workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) (f : ℝ → ℝ) :
    Commute (cfc f (workingHamiltonian n)) (collectiveSpin n a) :=
  (workingHamiltonian_commute_collectiveSpin n a).cfc_real f
private theorem Papers_arxiv_2607_21798_SpinIsotropy_trace_commutator {d : Type*} [Fintype d] (W X Y : Matrix d d ℂ)
    (h : Commute W X) : (W * (X * Y - Y * X)).trace = 0 := by
  rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle W Y X, ← h.eq, sub_self]
private theorem Papers_arxiv_2607_21798_SpinIsotropy_trace_sq_eq {d : Type*} [Fintype d] [DecidableEq d] (W X Y Z : Matrix d d ℂ)
    (hw : Commute W X) (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    (W * Y ^ 2).trace = (W * Z ^ 2).trace := by
  have h := Papers_arxiv_2607_21798_SpinIsotropy_trace_commutator W X (Y * Z) hw
  have hbr : X * (Y * Z) - (Y * Z) * X = Complex.I • (Z ^ 2 - Y ^ 2) := by
    calc
      _ = (X * Y - Y * X) * Z - Y * (Z * X - X * Z) := by noncomm_ring
      _ = _ := by rw [hxy, hzx, smul_mul_assoc, mul_smul_comm, smul_sub, pow_two, pow_two]
  rw [hbr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [mul_sub, trace_sub, sub_eq_zero] at hz
  exact hz.symm
theorem trace_cfc_collectiveSpin_z_sq (n : ℕ+) (f : ℝ → ℝ) :
    (cfc f (workingHamiltonian n) * totalSpinSquared n).trace =
      3 * (cfc f (workingHamiltonian n) * (collectiveSpin n 2) ^ 2).trace := by
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  have hy := Papers_arxiv_2607_21798_SpinIsotropy_trace_sq_eq _ _ _ _ (cfc_workingHamiltonian_commute_collectiveSpin n 0 f) hxy hzx
  have hx := Papers_arxiv_2607_21798_SpinIsotropy_trace_sq_eq _ _ _ _ (cfc_workingHamiltonian_commute_collectiveSpin n 1 f) hyz hxy
  rw [totalSpinSquared, Fin.sum_univ_three, mul_add, mul_add, trace_add, trace_add, ← hx, hy]
  ring
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped InnerProductSpace
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]
end Papers.arxiv_2607_21798
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity
namespace IsSl2StarRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl
private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
end InvariantOperator
section FiniteDimensionalSpectrum
private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩
variable [FiniteDimensional ℂ V]
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
section
namespace TauCeti.SU2
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)
end TauCeti.SU2
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section SpinHalfTensor
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl
private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card
private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl
private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega
end SpinHalfTensor
open TauCeti.SU2
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega
end Sl2StarRep
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
noncomputable def spinBasis (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : QubitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_flip {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2)
    (h : finTwoEquiv c = !(finTwoEquiv (σ i))) :
    spinBits (Function.update σ i c) = bitFlip i (spinBits σ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [spinBits, bitFlip] using h
  · simp [spinBits, bitFlip, hj]
private theorem cartesian_apply {n : ℕ} (a : Fin 3) (v : QubitSpace n) (b : Fin n → Bool) :
    (toEuclideanLin (collectiveSpin n a) v).ofLp b =
      ∑ i : Fin n, (1 / 2 : ℂ) * (toEuclideanLin (sitePauli a i) v).ofLp b := by
  simp [collectiveSpin, siteSpin, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
private theorem cartesian_z {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, cartesian_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [sitePauli_z, toEuclideanLin_pauliSiteZ, pauliZOp_apply, spinBasis_apply, spinBits, h,
      bitSpin, finTwoEquiv]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v +
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hf := update_flip σ i 1 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v -
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
  · have hf := update_flip σ i 0 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : QubitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    totalSpinSquared n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  change (∑ a : Fin 3, collectiveSpin n a ^ 2) = _
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (collectiveSpin n 0 + Complex.I • collectiveSpin n 1) = spinHalfTensorSp n := by
  apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_totalSpinSquared (n : ℕ) :
    inSpinBasis n (totalSpinSquared n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (collectiveSpin n 2) = spinHalfTensorSz n := Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (collectiveSpin n 0 - Complex.I • collectiveSpin n 1) =
      spinHalfTensorSm n := by
    apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower (n := n))
  rw [Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (QubitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (totalSpinSquared n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_totalSpinSquared, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_totalSpinSquared]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end Papers.arxiv_2607_21798
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
theorem eigenspaceProj_eq_zero_of_notMem_spectrum {A : Matrix d d 𝕜} {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : eigenspaceProj A μ = 0 := by
  rw [eigenspaceProj_def, ← cfc_zero ℝ A]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (by simp [ne_of_mem_of_not_mem hx hμ]) 1
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ := by
  rw [eigenspaceProj_def, ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem isStarProjection_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    IsStarProjection (eigenspaceProj A μ) :=
  ⟨eigenspaceProj_mul_self A μ, (isHermitian_eigenspaceProj A μ).isSelfAdjoint⟩
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def doubledSpins (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ Even (n - j)
theorem mem_doubledSpins {n j : ℕ} : j ∈ doubledSpins n ↔ j ≤ n ∧ Even (n - j) := by
  simp [doubledSpins]
noncomputable def spinProjector (n j : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  PaperLib.Matrix.eigenspaceProj (totalSpinSquared n) ((j / 2 : ℝ) * (j / 2 + 1))
theorem spinProjector_isStarProjection (n j : ℕ) : IsStarProjection (spinProjector n j) :=
  PaperLib.Matrix.isStarProjection_eigenspaceProj _ _
theorem spinProjector_toEuclideanLin (n j : ℕ) :
    toEuclideanLin (spinProjector n j) = (physicalSpinSector n j).starProjection := by
  rw [spinProjector, PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj
    (totalSpinSquared_isHermitian n)]
  simp [physicalSpinSector, casimirEigenvalue_def]
theorem spinProjector_on_spinSector {n j k : ℕ} {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n k) :
    toEuclideanLin (spinProjector n j) v = if j = k then v else 0 := by
  rw [spinProjector_toEuclideanLin]
  by_cases hj : j = k
  · subst k
    simpa using (Submodule.starProjection_eq_self_iff.mpr hv)
  · rw [if_neg hj]
    apply (physicalSpinSector n j).starProjection_apply_eq_zero_iff.mpr
    intro w hw
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (totalSpinSquared_isHermitian n)
    exact h.orthogonalFamily_eigenspaces (casimirEigenvalue_inj.ne hj) ⟨w, hw⟩ ⟨v, hv⟩
private theorem ext_spinSectors {n : ℕ} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : ∀ j (v : QubitSpace n), v ∈ physicalSpinSector n j →
      toEuclideanLin A v = toEuclideanLin B v) : A = B := by
  apply Matrix.toEuclideanLin.injective
  have hker : ⊤ ≤ LinearMap.ker (toEuclideanLin A - toEuclideanLin B) := by
    rw [← iSup_physicalSpinSector n]
    exact iSup_le fun j v hv ↦ sub_eq_zero.mpr (h j v hv)
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (hker (Submodule.mem_top (x := v)))
private theorem zero_in_missing_sector {n k : ℕ} (hk : k ∉ doubledSpins n)
    {v : QubitSpace n} (hv : v ∈ physicalSpinSector n k) : v = 0 := by
  have hdim : Module.finrank ℂ (physicalSpinSector n k) = 0 := by
    rw [finrank_physicalSpinSector, if_neg (fun h ↦ hk (mem_doubledSpins.mpr h)), mul_zero]
  simpa [Submodule.finrank_eq_zero.mp hdim] using hv
theorem sum_spinProjectors (n : ℕ) : ∑ j ∈ doubledSpins n, spinProjector n j = 1 := by
  apply ext_spinSectors
  intro k v hv
  rw [map_sum, LinearMap.sum_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  simp_rw [spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [hk]
  · simp [zero_in_missing_sector hk hv]
theorem workingHamiltonian_on_spinSector (n : ℕ+) (j : ℕ) {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n j) :
    toEuclideanLin (workingHamiltonian n) v = (workingEnergy n (j / 2) : ℂ) • v := by
  have he := Module.End.mem_eigenspace_iff.mp hv
  rw [workingHamiltonian_def, map_smul, LinearMap.smul_apply, he, smul_smul, workingEnergy_def,
    casimirEigenvalue_def]
  push_cast
  congr 1
  ring
theorem workingHamiltonian_cfc_resolution (n : ℕ+) (f : ℝ → ℝ) :
    cfc f (workingHamiltonian n) =
      ∑ j ∈ doubledSpins n, (f (workingEnergy n (j / 2)) : ℂ) • spinProjector n j := by
  apply ext_spinSectors
  intro k v hv
  rw [Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (hamiltonians_isHermitian n).2 f (μ := workingEnergy n (k / 2))
    (workingHamiltonian_on_spinSector n k hv), map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [smul_ite, hk]
  · simp [zero_in_missing_sector hk hv]
theorem trace_spinProjector (n j : ℕ) :
    (spinProjector n j).trace = (Module.finrank ℂ (physicalSpinSector n j) : ℂ) := by
  have h : LinearMap.IsProj (physicalSpinSector n j)
      (toEuclideanLin (spinProjector n j)) := by
    rw [spinProjector_toEuclideanLin]
    exact ⟨(physicalSpinSector n j).starProjection_apply_mem,
      fun _ hv ↦ Submodule.starProjection_eq_self_iff.mpr hv⟩
  rw [← h.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
theorem spinProjector_mul_casimir (n j : ℕ) :
    spinProjector n j * totalSpinSquared n =
      (((j / 2 : ℝ) * (j / 2 + 1) : ℝ) : ℂ) • spinProjector n j :=
  PaperLib.Matrix.IsHermitian.eigenspaceProj_mul (totalSpinSquared_isHermitian n) _
theorem spinProjector_mul (n j k : ℕ) :
    spinProjector n j * spinProjector n k = if j = k then spinProjector n j else 0 := by
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  · rw [if_neg h]
    apply PaperLib.Matrix.spectral_projectors_orthogonal
    intro he
    apply h
    apply Sl2StarRep.casimirEigenvalue_inj
    simpa [Sl2StarRep.casimirEigenvalue_def] using congrArg Complex.ofReal he
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem sum_doubledSpins_eq_sum_levels {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℕ → M) :
    ∑ j ∈ doubledSpins n, f j = ∑ u : SpinLevel n, f (twiceSectorSpin n u) := by
  symm
  apply Finset.sum_bij (fun u _ ↦ twiceSectorSpin n u)
  · intro u _
    have hu := twiceSectorSpin_add n u
    exact mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
  · intro a _ b _ hab
    have ha := twiceSectorSpin_add n a
    have hb := twiceSectorSpin_add n b
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_doubledSpins.mp hj
    let u : SpinLevel n := ⟨k, by omega⟩
    refine ⟨u, Finset.mem_univ _, ?_⟩
    have hu := twiceSectorSpin_add n u
    change 2 * k + twiceSectorSpin n u = _ at hu
    omega
  · intro _ _
    rfl
theorem trace_spinProjector_level (n : ℕ+) (u : SpinLevel n) :
    (spinProjector n (twiceSectorSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [trace_spinProjector]
  congr 1
  exact (congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _)
theorem trace_gibbsWeight_eq (n : ℕ+) (β : ℝ) :
    (cfc (fun x : ℝ ↦ Real.exp (-β * x)) (workingHamiltonian n)).trace =
      ((∑ u, spinGibbsWeight n β u : ℝ) : ℂ) := by
  rw [workingHamiltonian_cfc_resolution, sum_doubledSpins_eq_sum_levels, Matrix.trace_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.trace_smul, trace_spinProjector_level, smul_eq_mul, spinGibbsWeight]
  push_cast
  ring
theorem trace_gibbsWeight_spinProjector (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ((cfc (fun x : ℝ ↦ Real.exp (-β * x)) (workingHamiltonian n)) *
      spinProjector n (twiceSectorSpin n u)).trace = (spinGibbsWeight n β u : ℂ) := by
  rw [workingHamiltonian_cfc_resolution, Finset.sum_mul]
  simp_rw [Matrix.smul_mul, spinProjector_mul, smul_ite, smul_zero]
  have hu := twiceSectorSpin_add n u
  have hmem : twiceSectorSpin n u ∈ doubledSpins n :=
    mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
  rw [Finset.sum_ite_eq' _ _ _, if_pos hmem, Matrix.trace_smul, trace_spinProjector_level,
    smul_eq_mul, spinGibbsWeight]
  push_cast
  ring
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem thermalDensity_spinProjector (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    (thermalDensity (workingHamiltonian n) β * spinProjector n (twiceSectorSpin n u)).trace =
      (spinProbability n β u : ℂ) := by
  rw [thermalDensity, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, thermalPartition,
    thermalWeight, trace_gibbsWeight_eq, trace_gibbsWeight_spinProjector, Complex.ofReal_re,
    spinProbability, Complex.ofReal_inv, Complex.ofReal_div]
  ring
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def spinAdjoint {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
@[simp] theorem spinAdjoint_apply {d : Type*} [Fintype d] (A X : Matrix d d ℂ) :
    spinAdjoint A X = A * X - X * A := rfl
noncomputable def observableCasimir (n : ℕ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ∑ a, (spinAdjoint (collectiveSpin n a)) ^ 2
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := by
  have hp : Commute (sitePauli a i) (sitePauli b j) := by
    change _ * _ = _ * _
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · simp only [sitePauli_x, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp i j)
    · simp only [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
    · simp only [sitePauli_x, sitePauli_z, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteZ]
      exact (sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, sitePauli_x, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteX]
      exact (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp i j)
    · simp only [sitePauli_y, sitePauli_z, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_x, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_y, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteY]
      exact (sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm
    · simp only [sitePauli_z, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp i j)
  change _ * _ = _ * _
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp.eq]
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have hp : sitePauli a i * sitePauli (a + 1) i = Complex.I • sitePauli (a + 2) i := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, map_smul]
    fin_cases a
    · exact (toEuclideanLin_pauliSiteX i) ▸ (toEuclideanLin_pauliSiteY i) ▸
        (toEuclideanLin_pauliSiteZ i) ▸ pauliXOp_comp_pauliYOp_same i
    · exact (toEuclideanLin_pauliSiteY i) ▸ (toEuclideanLin_pauliSiteZ i) ▸
        (toEuclideanLin_pauliSiteX i) ▸ pauliYOp_comp_pauliZOp_same i
    · exact (toEuclideanLin_pauliSiteZ i) ▸ (toEuclideanLin_pauliSiteX i) ▸
        (toEuclideanLin_pauliSiteY i) ▸ pauliZOp_comp_pauliXOp_same i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
noncomputable def siteTwirl {n : ℕ} (i : Fin n) : BitObs[n] →ₗ[ℂ] BitObs[n] where
  toFun x := ∑ a, siteSpin a i * x * siteSpin a i
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
noncomputable def spinTwirl (n : ℕ) : BitObs[n] →ₗ[ℂ] BitObs[n] := ∑ i, siteTwirl i
theorem spinTwirl_apply (n : ℕ) (x : BitObs[n]) :
    spinTwirl n x = ∑ i, ∑ a, (siteSpin a i)ᴴ * x * siteSpin a i := by
  simp [spinTwirl, siteTwirl, (siteSpin_isHermitian _ _).eq]
private theorem siteTwirl_one {n : ℕ} (i : Fin n) : siteTwirl i 1 = (3 / 4 : ℂ) • 1 := by
  simpa [siteTwirl, pow_two] using site_casimir i
theorem spinTwirl_one (n : ℕ) : spinTwirl n 1 = (3 * n / 4 : ℂ) • 1 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteSpin_anticomm {n : ℕ} (i : Fin n) {a b : Fin 3} (hab : a ≠ b) :
    siteSpin a i * siteSpin b i = -(siteSpin b i * siteSpin a i) := by
  have h : b = a + 1 ∨ a = b + 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
  rcases h with rfl | rfl
  · rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  · rw [siteSpin_mul_anticyclic, siteSpin_mul_cyclic]
    module
private theorem siteTwirl_local {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteTwirl i (siteSpin a i) = (-1 / 4 : ℂ) • siteSpin a i := by
  have h (b : Fin 3) : siteSpin b i * siteSpin a i * siteSpin b i =
      (if b = a then (1 / 4 : ℂ) else -1 / 4) • siteSpin a i := by
    have hb : siteSpin b i * siteSpin b i = (1 / 4 : ℂ) • 1 := by
      simpa only [sq] using siteSpin_sq b i
    by_cases hba : b = a
    · subst a
      rw [hb, Matrix.smul_mul, one_mul, if_pos rfl]
    · rw [siteSpin_anticomm i hba, neg_mul, mul_assoc, hb, Matrix.mul_smul, mul_one,
        if_neg hba]
      module
  change ∑ b : Fin 3, siteSpin b i * siteSpin a i * siteSpin b i = _
  simp_rw [h]
  rw [← Finset.sum_smul]
  congr 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
private theorem siteTwirl_pull_left {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i (x * y) = x * siteTwirl i y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    x * ∑ a : Fin 3, siteSpin a i * y * siteSpin a i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc (siteSpin a i) x y, (h a).eq, mul_assoc x, mul_assoc x]
private theorem siteTwirl_pull_right {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) y) : siteTwirl i (x * y) = siteTwirl i x * y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    (∑ a : Fin 3, siteSpin a i * x * siteSpin a i) * y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, (h a).eq]
private noncomputable def otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a ^ 2
private noncomputable def siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a * siteSpin a i
private theorem site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (site_other_commute i a b).pow_right 2
private theorem other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (otherSpin i a * siteSpin a i) := by
    rw [← other_add_site i a, pow_two, add_mul, mul_add, mul_add, (site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem sum_siteCoupling (n : ℕ) :
    ∑ i : Fin n, siteCoupling i = totalSpinSquared n - (3 * n / 4 : ℂ) • 1 := by
  have h (i : Fin n) (a : Fin 3) : otherSpin i a * siteSpin a i =
      collectiveSpin n a * siteSpin a i - (1 / 4 : ℂ) • 1 := by
    rw [← other_add_site i a, add_mul, ← sq, siteSpin_sq, add_sub_cancel_right]
  unfold siteCoupling
  rw [Finset.sum_comm]
  have hcoll (a : Fin 3) : ∑ j, siteSpin (n := n) a j = collectiveSpin n a := rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoll, ← sq]
  change totalSpinSquared n - _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteTwirl_coupling {n : ℕ} (i : Fin n) :
    siteTwirl i (siteCoupling i) = (-1 / 4 : ℂ) • siteCoupling i := by
  unfold siteCoupling
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [siteTwirl_pull_left i _ _ (fun b ↦ site_other_commute i b a), siteTwirl_local,
      Matrix.mul_smul]
private theorem siteTwirl_other {n : ℕ} (i : Fin n) (x : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i x = (3 / 4 : ℂ) • x := by
  calc
    _ = siteTwirl i (x * 1) := by rw [mul_one]
    _ = x * siteTwirl i 1 := siteTwirl_pull_left i _ _ h
    _ = _ := by rw [siteTwirl_one, Matrix.mul_smul, mul_one]
private theorem siteTwirl_casimir {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n) =
      (3 / 4 : ℂ) • totalSpinSquared n - (2 : ℂ) • siteCoupling i := by
  rw [casimir_split i]
  simp only [map_add, map_smul, siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i),
    siteTwirl_one, siteTwirl_coupling]
  module
theorem spinTwirl_casimir (n : ℕ) :
    spinTwirl n (totalSpinSquared n) =
      (3 * n / 2 : ℂ) • 1 + (3 * n / 4 - 2 : ℂ) • totalSpinSquared n := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a * otherSpin i (a + 1) - otherSpin i (a + 1) * otherSpin i a =
      Complex.I • otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem coupling_square {n : ℕ} (i : Fin n) :
    siteCoupling i ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • siteCoupling i := by
  let r := otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((otherSpin i a * otherSpin i (a + 1) -
          otherSpin i (a + 1) * otherSpin i a) * _) = _
        rw [otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = siteCoupling i := by
    simp only [siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := siteCoupling i
  let Q := otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, site_otherCasimir_commute i, ?_, ?_⟩
  · rw [casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
private theorem siteTwirl_casimir_sq {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n ^ 2) = (3 / 4 : ℂ) • totalSpinSquared n ^ 2 -
      (2 : ℂ) • (totalSpinSquared n * siteCoupling i + siteCoupling i * totalSpinSquared n) +
      (2 : ℂ) • totalSpinSquared n - (3 / 2 : ℂ) • 1 - (6 : ℂ) • siteCoupling i := by
  let A := otherCasimir i + (3 / 4 : ℂ) • (1 : BitObs[n])
  let K := siteCoupling i
  have hc : totalSpinSquared n = A + (2 : ℂ) • K := casimir_split i
  have ha (a : Fin 3) : Commute (siteSpin a i) A :=
    (site_otherCasimir_commute i a).add_right ((Commute.one_right _).smul_right _)
  have hs : totalSpinSquared n ^ 2 = A ^ 2 + (2 : ℂ) • (A * K + K * A) + (4 : ℂ) • K ^ 2 := by
    rw [hc]
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hk : K ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := coupling_square i
  have hkk : K * K = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := by simpa only [sq] using hk
  rw [hs, hc]
  simp only [map_add, map_smul, siteTwirl_other i (A ^ 2) (fun a ↦ (ha a).pow_right 2),
    siteTwirl_pull_left i A K ha, siteTwirl_pull_right i K A ha, hk, map_sub,
    siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i)]
  simp only [K, siteTwirl_coupling] at *
  simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hkk]
  module
theorem spinTwirl_casimir_sq (n : ℕ) : spinTwirl n (totalSpinSquared n ^ 2) =
    (3 * n : ℂ) • 1 + (5 * n - 6 : ℂ) • totalSpinSquared n +
      (3 * n / 4 - 4 : ℂ) • totalSpinSquared n ^ 2 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, ← sq]
  module
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
    (hY : Y * Q ^ 2 = (2 * t + 1 / 2) • (Y * Q) - (t ^ 2 - t / 2 - 3 / 16) • Y)
    (hR : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R) :
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) • (Y * R) = 0 := by
  have l₀ := congrArg (fun B ↦ B * R) hY
  have r₀ := congrArg (fun B ↦ Y * B) hR
  have l₁ := congrArg (fun B ↦ B * Q * R) hY
  have r₁ := congrArg (fun B ↦ Y * Q * B) hR
  simp only [sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    at l₀ r₀ l₁ r₁
  linear_combination (norm := module)
    (4 * (t - s)) • l₀ + (2 : ℂ) • (l₁ - r₁) +
      (t + s - 1 / 2 - 2 * (2 * t + 1 / 2)) • (l₀ - r₀)
private theorem local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
    let t : ℂ := (j : ℂ) / 2 * (j / 2 + 1)
    let s : ℂ := (k : ℂ) / 2 * (k / 2 + 1)
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) •
      (spinProjector n j * siteSpin a i * spinProjector n k) = 0 := by
  intro t s
  let C := totalSpinSquared n
  let P := spinProjector n j
  let R := spinProjector n k
  let S := siteSpin a i
  have hp : P * C = t • P := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] using spinProjector_mul_casimir n j
  have hr : C * R = s • R := by
    have h := congrArg Matrix.conjTranspose (spinProjector_mul_casimir n k)
    have hs : (spinProjector n k)ᴴ = spinProjector n k :=
      (spinProjector_isStarProjection n k).isSelfAdjoint
    simpa [Matrix.conjTranspose_mul, (totalSpinSquared_isHermitian n).eq, hs] using h
  obtain ⟨Q, hSQ, hCQ, hQ⟩ := exists_siteComplementCasimir i
  change Q ^ 2 = (2 : ℂ) • (C * Q) + (1 / 2 : ℂ) • Q - C ^ 2 +
    (1 / 2 : ℂ) • C + (3 / 16 : ℂ) • 1 at hQ
  change Commute C Q at hCQ
  have hS : Commute S Q := hSQ a
  have hl : P * Q ^ 2 = (2 * t + 1 / 2) • (P * Q) - (t ^ 2 - t / 2 - 3 / 16) • P := by
    rw [hQ]
    simp only [mul_add, mul_sub, Matrix.mul_smul, sq, ← mul_assoc, hp, Matrix.smul_mul, mul_one]
    module
  have hrl : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R := by
    rw [hQ, hCQ.eq]
    simp only [add_mul, sub_mul, Matrix.smul_mul, sq, mul_assoc, hr, Matrix.mul_smul, one_mul]
    module
  apply quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := local_selection_polynomial i a j k
  dsimp only at h
  have hd : (j : ℂ) - k ≠ 0 := by exact_mod_cast (show (j : ℤ) - k ≠ 0 by omega)
  have hm : (j : ℂ) - k - 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k - 2 ≠ 0 by omega)
  have hp : (j : ℂ) - k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k + 2 ≠ 0 by omega)
  have hs : (j : ℂ) + k ≠ 0 := by exact_mod_cast (show (j : ℤ) + k ≠ 0 by omega)
  have h₂ : (j : ℂ) + k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 2 ≠ 0 by omega)
  have h₄ : (j : ℂ) + k + 4 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 4 ≠ 0 by omega)
  apply (smul_eq_zero.mp h).resolve_left
  have hf : ((j : ℂ) - k) * (j + k + 2) * (j - k - 2) * (j - k + 2) *
      (j + k) * (j + k + 4) / 64 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd h₂) hm) hp) hs) h₄) (by norm_num)
  convert hf using 1
  ring_nf
theorem spinProjector_mul_twirl_eq_zero_of_nonadjacent (n j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * spinTwirl n (spinProjector n k) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc,
    siteSpin_block_eq_zero_of_nonadjacent _ _ j k h₀ hup hdown, zero_mul, Finset.sum_const_zero]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Sl2StarRep
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem spinProjector_casimir' (n j : ℕ) :
    spinProjector n j * totalSpinSquared n = casimirEigenvalue j • spinProjector n j := by
  simpa [casimirEigenvalue_def] using spinProjector_mul_casimir n j
private theorem spinProjector_casimir_sq (n j : ℕ) :
    spinProjector n j * totalSpinSquared n ^ 2 = casimirEigenvalue j ^ 2 • spinProjector n j := by
  rw [sq, ← mul_assoc, spinProjector_casimir', Matrix.smul_mul, spinProjector_casimir',
    smul_smul, sq]
private theorem radial_interpolation (n j k : ℕ) (hk : k ∈ doubledSpins n) (x y : ℂ)
    (hz : ∀ m, m ∈ doubledSpins n → m ≠ k → (j = m ∨ j + 2 = m ∨ m + 2 = j) →
      casimirEigenvalue m = x ∨ casimirEigenvalue m = y) :
    ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
      (spinProjector n j * spinTwirl n (spinProjector n k)) =
    (3 * n + (5 * n - 6) * casimirEigenvalue j +
      (3 * n / 4 - 4) * casimirEigenvalue j ^ 2 -
      (x + y) * (3 * n / 2 + (3 * n / 4 - 2) * casimirEigenvalue j) +
      x * y * (3 * n / 4)) • spinProjector n j := by
  let F : BitObs[n] := totalSpinSquared n ^ 2 - (x + y) • totalSpinSquared n + (x * y) • 1
  have hf : F = ∑ m ∈ doubledSpins n,
      ((casimirEigenvalue m - x) * (casimirEigenvalue m - y)) • spinProjector n m := by
    calc
      F = (∑ m ∈ doubledSpins n, spinProjector n m) * F := by rw [sum_spinProjectors, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        simp only [F, mul_add, mul_sub, Matrix.mul_smul, mul_one,
          spinProjector_casimir', spinProjector_casimir_sq]
        module
  have hrow : spinProjector n j * spinTwirl n F =
      ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
        (spinProjector n j * spinTwirl n (spinProjector n k)) := by
    rw [hf, map_sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k hk, map_smul, Matrix.mul_smul]
    intro m hm hmk
    rw [map_smul, Matrix.mul_smul]
    by_cases h : j = m ∨ j + 2 = m ∨ m + 2 = j
    · rcases hz m hm hmk h with h | h <;> simp [h]
    · push Not at h
      rw [spinProjector_mul_twirl_eq_zero_of_nonadjacent n j m h.1 h.2.1 h.2.2, smul_zero]
  rw [← hrow]
  simp only [F, map_add, map_sub, map_smul, spinTwirl_one, spinTwirl_casimir,
    spinTwirl_casimir_sq, mul_add, mul_sub, Matrix.mul_smul, mul_one,
    spinProjector_casimir', spinProjector_casimir_sq]
  module
theorem spinProjector_mul_twirl_from_succ (n j : ℕ) (hk : j + 2 ∈ doubledSpins n) :
    spinProjector n j * spinTwirl n (spinProjector n (j + 2)) =
      (((j : ℂ) + 3) * (n - j) / (4 * (j + 1))) • spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue j
  have h := radial_interpolation n j (j + 2) hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hm rfl).elim
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue (j + 2) - x) * (casimirEigenvalue (j + 2) - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_from_pred (n j : ℕ) (hk : j ∈ doubledSpins n) :
    spinProjector n (j + 2) * spinTwirl n (spinProjector n j) =
      (((j : ℂ) + 1) * (n + j + 4) / (4 * (j + 3))) • spinProjector n (j + 2) := by
  let x := casimirEigenvalue (j + 2)
  let y := casimirEigenvalue (j + 2 + 2)
  have h := radial_interpolation n (j + 2) j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega)
  have hd : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 3 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_self_pos (n j : ℕ) (hk : j ∈ doubledSpins n) (hj : 0 < j) :
    spinProjector n j * spinTwirl n (spinProjector n j) = (((n : ℂ) + 2) / 4) •
      spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue (j + 2)
  have h := radial_interpolation n j j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact (hm rfl).elim
    · exact Or.inr rfl
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero hd h₂) using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  ring
theorem spinProjector_mul_twirl_self_zero (n : ℕ) (hk : 0 ∈ doubledSpins n) :
    spinProjector n 0 * spinTwirl n (spinProjector n 0) = 0 := by
  have h := radial_interpolation n 0 0 hk 2 2 (by
    intro m _ hm hh
    have : m = 2 := by omega
    subst m
    norm_num [casimirEigenvalue_def])
  norm_num [casimirEigenvalue_def] at h
  have hz : (3 : ℂ) * n - 4 * (3 * n / 2) + 4 * (3 * n / 4) = 0 := by ring
  rw [hz, zero_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
variable {ι d a : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype a]
omit [DecidableEq d] in
theorem projector_component (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    P v * sectorComponent E P J ω =
      ∑ u, if E v - E u = ω then P v * J * P u else 0 := by
  classical
  simp only [sectorComponent, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero,
    ← mul_assoc, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
omit [DecidableEq d] in
private theorem component_gain (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * P v * B =
      ∑ u, if E v - E u = ω then P u * (Jᴴ * P v * J) * P u else 0 := by
  classical
  intro B
  have hpp (A : Matrix d d ℂ) : P v * (P v * A) = P v * A := by
    rw [← mul_assoc, hP, if_pos rfl]
  have heq : Bᴴ * P v * B = (P v * B)ᴴ * (P v * B) := by
    simp only [Matrix.conjTranspose_mul, hstar, mul_assoc, hpp]
  rw [heq]
  change (P v * sectorComponent E P J ω)ᴴ * (P v * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E v - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (k : ι) : E v - E k = ω ↔ k = u := by
      constructor
      · intro hk
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, hpp]
  · push Not at hex
    simp [hex]
omit [DecidableEq ι] [Fintype d] [DecidableEq d] in
private theorem frequency_sum (E : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ u, f u ∈ sectorFrequencies E) (w : ℝ → ℝ) (X : a → ι → Matrix d d ℂ) :
    ∑ ω ∈ sectorFrequencies E, w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, w (f u) • ∑ q, X q u := by
  classical
  have hex (ω : ℝ) : w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, if f u = ω then w ω • (∑ q, X q u) else 0 := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = ω <;> simp [hu]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [hf]
omit [DecidableEq d] in
private theorem component_gain_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (J : Matrix d d ℂ) (ω : ℝ) :
    let B := sectorComponent E P J ω
    Bᴴ * X * B = ∑ u, if E k - E u = ω then P u * (Jᴴ * X * J) * P u else 0 := by
  intro B
  have heq : Bᴴ * X * B = (P k * B)ᴴ * X * (P k * B) := by
    rw [Matrix.conjTranspose_mul, hstar, mul_assoc Bᴴ (P k) X, hL,
      ← mul_assoc (Bᴴ * X) (P k) B, mul_assoc Bᴴ X (P k), hR]
  rw [heq]
  change (P k * sectorComponent E P J ω)ᴴ * X * (P k * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E k - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (v : ι) : E k - E v = ω ↔ v = u := by
      constructor
      · intro hv
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, ← mul_assoc X (P k), hR, hL]
  · push Not at hex
    simp [hex]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def spinLevelEnergy (n : ℕ+) (u : SpinLevel n) : ℝ :=
  workingEnergy n (twiceSectorSpin n u / 2)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  let s : ℝ := twiceSectorSpin n u / 2
  let t : ℝ := twiceSectorSpin n v / 2
  change -(s * (s + 1)) / (n : ℕ) = -(t * (t + 1)) / (n : ℕ) at h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he := (div_left_inj' hn).mp h
  have hst : 0 < s + t + 1 := by dsimp [s, t]; positivity
  have hz : (s - t) * (s + t + 1) = 0 := by nlinarith only [he]
  have hsame := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hst.ne')
  have hj : twiceSectorSpin n u = twiceSectorSpin n v := by
    exact_mod_cast (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hsame
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  apply Fin.ext
  omega
private theorem projector_resolution_at (n : ℕ+) (μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) μ =
      ∑ u : SpinLevel n, if spinLevelEnergy n u = μ then spinProjector n (twiceSectorSpin n u)
        else 0 := by
  classical
  rw [PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_cfc_resolution,
    sum_doubledSpins_eq_sum_levels]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : spinLevelEnergy n u = μ
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
theorem workingHamiltonian_eigenspaceProj_level (n : ℕ+) (u : SpinLevel n) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) (spinLevelEnergy n u) =
      spinProjector n (twiceSectorSpin n u) := by
  rw [projector_resolution_at]
  simp [(spinLevelEnergy_injective n).eq_iff]
theorem working_energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 ↔
      ∃ u, spinLevelEnergy n u = μ := by
  let H := workingHamiltonian n
  have hH : H.IsHermitian := (hamiltonians_isHermitian n).2
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz := projector_resolution_at n μ
    simp only [hnone, ite_false, Finset.sum_const_zero] at hz
    change PaperLib.Matrix.eigenspaceProj H μ = 0 at hz
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hμ
    have hz := PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum hμ
    change PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) _ = 0 at hz
    rw [workingHamiltonian_eigenspaceProj_level] at hz
    have htrace := trace_spinProjector_level n u
    rw [hz, Matrix.trace_zero] at htrace
    have hpos := spinSectorDimension_pos u (twiceSectorSpin n u)
    exact (Nat.cast_ne_zero.mpr hpos.ne' : (spinSectorDimension u (twiceSectorSpin n u) : ℂ) ≠ 0)
      htrace.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) :
    SpinLevel n ≃ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 :=
  Equiv.ofBijective
    (fun u ↦ ⟨spinLevelEnergy n u, (working_energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (working_energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
theorem spinLevelEnergyEquiv_val (n : ℕ+) (u : SpinLevel n) :
    ((spinLevelEnergyEquiv n u : energyLevels _ _) : ℝ) = spinLevelEnergy n u := rfl
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinLevelProjector (n : ℕ+) (u : SpinLevel n) :
    Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ :=
  spinProjector n (twiceSectorSpin n u)
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have he : twiceSectorSpin n u = twiceSectorSpin n v ↔ u = v := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp [spinLevelProjector, spinProjector_mul, he]
private theorem doubled_mem (n : ℕ+) (v : SpinLevel n) :
    twiceSectorSpin n v ∈ doubledSpins n := by
  have h := twiceSectorSpin_add n v
  exact mem_doubledSpins.mpr ⟨by omega, ⟨v.val, by omega⟩⟩
theorem spinLevel_twirl_offdiag (n : ℕ+) {u v : SpinLevel n} (hne : v ≠ u) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      (if u.val = v.val + 1 then spinUpProposal u (twiceSectorSpin n u)
       else if v.val = u.val + 1 then spinDownProposal u (twiceSectorSpin n u) else 0) •
        spinLevelProjector n u := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have hmem := doubled_mem n v
  have hsum : (n : ℕ) = 2 * u.val + twiceSectorSpin n u := hu.symm
  have hsum' : ((n : ℕ) : ℂ) = 2 * (u.val : ℂ) + (twiceSectorSpin n u : ℂ) := by
    exact_mod_cast hsum
  unfold spinLevelProjector
  by_cases hup : u.val = v.val + 1
  · have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
    rw [if_pos hup, hj, spinProjector_mul_twirl_from_succ _ _ (hj ▸ hmem),
      ← Complex.coe_smul]
    congr 1
    simp only [spinUpProposal, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, hsum']
    field_simp
    ring
  rw [if_neg hup]
  by_cases hdown : v.val = u.val + 1
  · have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
    rw [if_pos hdown, hj, spinProjector_mul_twirl_from_pred _ _ hmem, ← Complex.coe_smul]
    congr 1
    simp only [spinDownProposal, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast, hsum', hj]
    field_simp
    ring
  have hvu : v.val ≠ u.val := fun h ↦ hne (Fin.ext h)
  rw [if_neg hdown, zero_smul]
  apply spinProjector_mul_twirl_eq_zero_of_nonadjacent <;> omega
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def projectedMagnetization (n : ℕ+) (o : SpinLevel n → ℂ) :
    BitObs[(n : ℕ)] := ∑ u, o u • (spinLevelProjector n u * collectiveSpin n 2)
theorem spinLevelProjector_cfc (n : ℕ+) (u : SpinLevel n) :
    spinLevelProjector n u =
      cfc (Set.indicator {spinLevelEnergy n u} 1) (workingHamiltonian n) := by
  rw [← PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_eigenspaceProj_level]
  rfl
theorem thermalWeight_spinLevelProjector (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    thermalWeight (workingHamiltonian n) β * spinLevelProjector n u =
      (Real.exp (-β * spinLevelEnergy n u) : ℂ) • spinLevelProjector n u := by
  rw [thermalWeight, workingHamiltonian_cfc_resolution, sum_doubledSpins_eq_sum_levels]
  change (∑ v : SpinLevel n, (Real.exp (-β * spinLevelEnergy n v) : ℂ) •
    spinLevelProjector n v) * spinLevelProjector n u = _
  simp only [Finset.sum_mul, Matrix.smul_mul, spinLevelProjector_mul, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem density_projector (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∃ z : ℂ, thermalDensity (workingHamiltonian n) β * spinLevelProjector n u =
      z • spinLevelProjector n u := by
  unfold thermalDensity
  rw [Matrix.smul_mul, thermalWeight_spinLevelProjector, ← Complex.coe_smul, smul_smul]
  exact ⟨_, rfl⟩
private theorem sector_z_sq_trace (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    let s := (twiceSectorSpin n u : ℝ) / 2
    (thermalDensity (workingHamiltonian n) β * spinLevelProjector n u *
      collectiveSpin n 2 ^ 2).trace = ((s * (s + 1) * spinProbability n β u / 3 : ℝ) : ℂ) := by
  intro s
  have h := trace_cfc_collectiveSpin_z_sq n (Set.indicator {spinLevelEnergy n u} 1)
  rw [← spinLevelProjector_cfc] at h
  have hc : spinLevelProjector n u * totalSpinSquared n = ((s * (s + 1) : ℝ) : ℂ) •
      spinLevelProjector n u := spinProjector_mul_casimir n _
  rw [hc, Matrix.trace_smul, smul_eq_mul] at h
  have hρ : (thermalDensity (workingHamiltonian n) β * spinLevelProjector n u).trace =
      (spinProbability n β u : ℂ) := thermalDensity_spinProjector n β u
  obtain ⟨z, hz⟩ := density_projector n β u
  rw [hz, Matrix.trace_smul, smul_eq_mul] at hρ
  rw [hz, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_mul, ← hρ]
  linear_combination -(z / 3) * h
private theorem projectedKMS_pair (n : ℕ+) (β : ℝ) (u v : SpinLevel n) :
    let E := workingHamiltonian n
    let P := spinLevelProjector n
    let Z := collectiveSpin n 2
    let s := (twiceSectorSpin n u : ℝ) / 2
    gibbsKMS E β (P u * Z) (P v * Z) =
        if u = v then ((s * (s + 1) * spinProbability n β u / 3 : ℝ) : ℂ) else 0 := by
  intro H P Z s
  let W := thermalWeight H (β / 2)
  have hp (w : SpinLevel n) : (P w)ᴴ = P w := (spinProjector_isStarProjection n _).isSelfAdjoint
  have hzp (w : SpinLevel n) : Commute (P w) Z := by
    change Commute (spinLevelProjector n w) Z
    rw [spinLevelProjector_cfc]
    exact cfc_workingHamiltonian_commute_collectiveSpin n 2 _
  have hwp (w : SpinLevel n) : Commute W (P w) := by
    change Commute (cfc _ (workingHamiltonian n)) (spinLevelProjector n w)
    rw [spinLevelProjector_cfc]
    exact cfc_commute_cfc ..
  have hwz : Commute W Z := cfc_workingHamiltonian_commute_collectiveSpin n 2 _
  have hww : W * W = thermalWeight H β := by
    rw [show W * W = _ from thermalWeight_mul H (β / 2) (β / 2), show β / 2 + β / 2 = β by ring]
  have hprod : W * (P u * Z)ᴴ * W * (P v * Z) = thermalWeight H β * (P u * P v) * Z ^ 2 := by
    rw [Matrix.conjTranspose_mul, (collectiveSpin_isHermitian n 2).eq, hp]
    change W * (Z * P u) * W * (P v * Z) = _
    rw [mul_assoc W _ W, ← (hwz.mul_right (hwp u)).eq, ← mul_assoc W W, hww]
    simp only [mul_assoc, sq, ← (hzp u).eq, ← mul_assoc Z (P v),
      ← (hzp v).eq]
  rw [gibbsKMS]
  change (W * (P u * Z)ᴴ * W * (P v * Z)).trace / _ = _
  rw [hprod, spinLevelProjector_mul]
  by_cases he : u = v
  · subst v
    rw [if_pos rfl, if_pos rfl, ← sector_z_sq_trace n β u]
    simp [H, Z, thermalDensity, Matrix.trace_smul, Complex.real_smul, div_eq_inv_mul]
  · simp [he]
theorem gibbsKMS_projectedMagnetization (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ) :
    gibbsKMS (workingHamiltonian n) β (projectedMagnetization n o) (projectedMagnetization n o) =
      ((∑ u : SpinLevel n, let s := (twiceSectorSpin n u : ℝ) / 2
        spinProbability n β u * (s * (s + 1)) * ‖o u‖ ^ 2 / 3 : ℝ) : ℂ) := by
  let B := fun u ↦ spinLevelProjector n u * collectiveSpin n 2
  have hpair (u v : SpinLevel n) := projectedKMS_pair n β u v
  dsimp only at hpair
  change gibbsKMS _ β (∑ u, o u • B u) (∑ v, o v • B v) = _
  have hex : gibbsKMS (workingHamiltonian n) β (∑ u, o u • B u) (∑ v, o v • B v) =
      ∑ u, ∑ v, ((starRingEnd ℂ) (o u) * o v) * gibbsKMS (workingHamiltonian n) β (B u) (B v) := by
    simp only [gibbsKMS, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.mul_sum,
      Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.star_def, smul_eq_mul, Finset.sum_div, mul_div_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hex, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [B, hpair, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  ring
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem collective_siteSpin_cyclic {n : ℕ} (i : Fin n) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpin (a+1) i) = Complex.I • siteSpin (a+2) i ∧
    spinAdjoint (collectiveSpin n a) (siteSpin (a+2) i) = -Complex.I • siteSpin (a+1) i := by
  have hf (a b : Fin 3) : spinAdjoint (collectiveSpin n a) (siteSpin b i) =
      spinAdjoint (siteSpin a i) (siteSpin b i) := by
    simp only [spinAdjoint_apply, collectiveSpin]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      exact sub_eq_zero.mpr (siteSpin_commute_of_ne a b hji).eq
    · simp
  have h (a : Fin 3) : spinAdjoint (siteSpin a i) (siteSpin (a+1) i) =
      Complex.I • siteSpin (a+2) i := by
    rw [spinAdjoint_apply, siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  rw [hf, hf]
  refine ⟨h a, ?_⟩
  have h₁ : a + 2 + 1 = a := by fin_cases a <;> rfl
  have h₂ : a + 2 + 2 = a + 1 := by fin_cases a <;> rfl
  have hx := h (a+2)
  rw [h₁, h₂] at hx
  rw [show spinAdjoint (siteSpin a i) (siteSpin (a+2) i) =
    -spinAdjoint (siteSpin (a+2) i) (siteSpin a i)
    by simp only [spinAdjoint_apply]; abel, hx, neg_smul]
private theorem trace_comm_hs {d : Type*} [Fintype d] {S : Matrix d d ℂ} (hS : S.IsHermitian)
    (A B : Matrix d d ℂ) :
    ((spinAdjoint S A)ᴴ * B).trace = (Aᴴ * spinAdjoint S B).trace := by
  simp only [spinAdjoint_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hS.eq,
    sub_mul, mul_sub,
    Matrix.trace_sub, mul_assoc]
  rw [← Matrix.trace_mul_cycle' Aᴴ B S]
noncomputable def siteSpinBlock (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ))
    (a : Fin 3) : BitObs[(n : ℕ)] := spinLevelProjector n v * siteSpin a i * spinLevelProjector n u
private theorem collective_comm_block (n : ℕ+) (u v : SpinLevel n) (a : Fin 3)
    (J : BitObs[(n : ℕ)]) :
    spinAdjoint (collectiveSpin n a) (spinLevelProjector n v * J * spinLevelProjector n u) =
      spinLevelProjector n v * (spinAdjoint (collectiveSpin n a) J) * spinLevelProjector n u := by
  have h (s : SpinLevel n) : Commute (spinLevelProjector n s) (collectiveSpin n a) := by
    rw [spinLevelProjector_cfc]
    exact cfc_workingHamiltonian_commute_collectiveSpin n a _
  simp only [spinAdjoint_apply, mul_sub, sub_mul, mul_assoc, (h u).eq]
  rw [← mul_assoc (collectiveSpin n a) (spinLevelProjector n v), ← (h v).eq, mul_assoc]
theorem siteSpinBlock_cyclic (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ)) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpinBlock n u v i (a+1)) =
        Complex.I • siteSpinBlock n u v i (a+2) ∧
      spinAdjoint (collectiveSpin n a) (siteSpinBlock n u v i (a+2)) =
        -Complex.I • siteSpinBlock n u v i (a+1) := by
  simp only [siteSpinBlock, collective_comm_block, (collective_siteSpin_cyclic i a).1,
    (collective_siteSpin_cyclic i a).2, Matrix.mul_smul, Matrix.smul_mul, and_self]
theorem siteSpinBlock_norm_isotropic (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ)) (a b : Fin 3) :
    let B := siteSpinBlock n u v i
    ((B a)ᴴ * B a).trace = ((B b)ᴴ * B b).trace := by
  intro B
  have h (c : Fin 3) :
      ((B (c+2))ᴴ * B (c+2)).trace = ((B (c+1))ᴴ * B (c+1)).trace := by
    have hh := trace_comm_hs (collectiveSpin_isHermitian n c) (B (c+1)) (B (c+2))
    have hp := siteSpinBlock_cyclic n u v i c
    change spinAdjoint _ (B (c+1)) = Complex.I • B (c+2) ∧
      spinAdjoint _ (B (c+2)) = -Complex.I • B (c+1) at hp
    rw [hp.1, hp.2, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hh
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hh
  have h₂₁ : ((B 2)ᴴ * B 2).trace = ((B 1)ᴴ * B 1).trace := h 0
  have h₀₂ : ((B 0)ᴴ * B 0).trace = ((B 2)ᴴ * B 2).trace := h 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;> simp only [h₀₂, h₂₁]
theorem siteSpinBlock_comm_z_trace (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ)) :
    let B := siteSpinBlock n u v i
    let D := fun a ↦ spinAdjoint (collectiveSpin n 2) (B a)
    ∑ a : Fin 3, ((D a)ᴴ * D a).trace = (2 / 3 : ℂ) * ∑ a : Fin 3, ((B a)ᴴ * B a).trace := by
  intro B D
  have hx : D 0 = Complex.I • B 1 := (siteSpinBlock_cyclic n u v i 2).1
  have hy : D 1 = -Complex.I • B 0 := (siteSpinBlock_cyclic n u v i 2).2
  have hz : D 2 = 0 := by
    change spinAdjoint _ (spinLevelProjector n v * siteSpin 2 i * spinLevelProjector n u) = 0
    rw [collective_comm_block, spinAdjoint_apply,
      sub_eq_zero.mpr (sub_eq_zero.mp (siteSpin_commutators_collectiveSpin_z i).2.2).symm,
      mul_zero, zero_mul]
  have h₀₁ : ((B 0)ᴴ * B 0).trace = ((B 1)ᴴ * B 1).trace :=
    siteSpinBlock_norm_isotropic n u v i 0 1
  have h₂₁ : ((B 2)ᴴ * B 2).trace = ((B 1)ᴴ * B 1).trace :=
    siteSpinBlock_norm_isotropic n u v i 2 1
  simp [Fin.sum_univ_three, hx, hy, hz, h₀₁, h₂₁, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinProposalCoefficient (n : ℕ+) (v u : SpinLevel n) : ℝ :=
  if v = u then if twiceSectorSpin n u = 0 then 0 else ((n : ℕ) + 2 : ℝ) / 4
  else spinJumpRate n 0 v u
theorem spinLevel_twirl (n : ℕ+) (v u : SpinLevel n) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      spinProposalCoefficient n v u • spinLevelProjector n u := by
  unfold spinProposalCoefficient
  by_cases he : v = u
  · subst v
    rw [if_pos rfl]
    have hu := twiceSectorSpin_add n u
    have hmem : twiceSectorSpin n u ∈ doubledSpins n :=
      mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
    by_cases h : twiceSectorSpin n u = 0
    · simp only [spinLevelProjector, h, spinProjector_mul_twirl_self_zero _ (h ▸ hmem), ite_true,
        zero_smul]
    · rw [if_neg h, spinLevelProjector, spinProjector_mul_twirl_self_pos _ _ hmem
        (Nat.pos_of_ne_zero h), ← Complex.coe_smul]
      push_cast
      rfl
  · simp [he, spinLevel_twirl_offdiag n he, spinJumpRate, spinAcceptance]
private theorem spinLevelProjector_hermitian (n : ℕ+) (u : SpinLevel n) :
    (spinLevelProjector n u)ᴴ = spinLevelProjector n u :=
  (spinProjector_isStarProjection n _).isSelfAdjoint
theorem siteSpinBlock_adjoint (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ)) (a : Fin 3) :
    (siteSpinBlock n u v i a)ᴴ = siteSpinBlock n v u i a := by
  simp only [siteSpinBlock, Matrix.conjTranspose_mul, spinLevelProjector_hermitian,
    (siteSpin_isHermitian _ _).eq, mul_assoc]
theorem siteSpinBlock_gram (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    ∑ k, (B k)ᴴ * B k = spinProposalCoefficient n v u • spinLevelProjector n u := by
  intro B
  let P := spinLevelProjector n
  have he (a : Fin 3) (i : Fin (n : ℕ)) : (B (a,i))ᴴ * B (a,i) =
      P u * ((siteSpin a i)ᴴ * P v * siteSpin a i) * P u := by
    have hid : P v * P v = P v := by rw [spinLevelProjector_mul, if_pos rfl]
    dsimp only [B]
    rw [siteSpinBlock_adjoint]
    simp only [siteSpinBlock, (siteSpin_isHermitian _ _).eq]
    change (P u * siteSpin a i * P v) * (P v * siteSpin a i * P u) = _
    simp only [mul_assoc]
    rw [← mul_assoc (P v) (P v), hid]
  calc
    _ = P u * spinTwirl n (P v) * P u := by
      rw [spinTwirl_apply, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [he, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [spinLevel_twirl, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl]
noncomputable def radialTransitionMass (n : ℕ+) (u v : SpinLevel n) : ℂ :=
  (spinProposalCoefficient n v u : ℂ) * (spinLevelProjector n u).trace
theorem siteSpinBlock_total_trace (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    ∑ k, ((B k)ᴴ * B k).trace = radialTransitionMass n u v := by
  intro B
  rw [← Matrix.trace_sum, siteSpinBlock_gram, Matrix.trace_smul, Complex.real_smul]
  rfl
theorem radialTransitionMass_symm (n : ℕ+) (u v : SpinLevel n) :
    radialTransitionMass n u v = radialTransitionMass n v u := by
  rw [← siteSpinBlock_total_trace, ← siteSpinBlock_total_trace]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_comm, siteSpinBlock_adjoint, siteSpinBlock_adjoint]
private theorem spinLevel_trace_z_sq (n : ℕ+) (u : SpinLevel n) :
    let s := (twiceSectorSpin n u : ℝ) / 2
    (spinLevelProjector n u * (collectiveSpin n 2) ^ 2).trace =
      ((s * (s+1) / 3 : ℝ) : ℂ) * (spinLevelProjector n u).trace := by
  intro s
  have h := trace_cfc_collectiveSpin_z_sq n (Set.indicator {spinLevelEnergy n u} 1)
  rw [← spinLevelProjector_cfc] at h
  have hc : spinLevelProjector n u * totalSpinSquared n =
      ((s * (s+1) : ℝ) : ℂ) • spinLevelProjector n u := spinProjector_mul_casimir n _
  rw [hc, Matrix.trace_smul, smul_eq_mul] at h
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination -h / 3
theorem siteSpinBlock_source_z_sq (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    let Z := collectiveSpin n 2
    let s := (twiceSectorSpin n u : ℝ) / 2
    ∑ k, ((B k * Z)ᴴ * (B k * Z)).trace =
      ((s * (s+1) / 3 : ℝ) : ℂ) * radialTransitionMass n u v := by
  intro B Z s
  have he (k) : ((B k * Z)ᴴ * (B k * Z)).trace = ((B k)ᴴ * B k * Z ^ 2).trace := by
    rw [Matrix.conjTranspose_mul, (collectiveSpin_isHermitian n 2).eq]
    change (Z * (B k)ᴴ * (B k * Z)).trace = _
    rw [mul_assoc, ← mul_assoc (B k)ᴴ, Matrix.trace_mul_comm Z, mul_assoc, ← sq Z]
  simp_rw [he]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, siteSpinBlock_gram, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, spinLevel_trace_z_sq, radialTransitionMass]
  ring
theorem siteSpinBlock_target_z_sq (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    let Z := collectiveSpin n 2
    let t := (twiceSectorSpin n v : ℝ) / 2
    ∑ k, ((Z * B k)ᴴ * (Z * B k)).trace =
      ((t * (t+1) / 3 : ℝ) : ℂ) * radialTransitionMass n u v := by
  intro B Z t
  rw [radialTransitionMass_symm, ← siteSpinBlock_source_z_sq n v u]
  apply Finset.sum_congr rfl
  intro k _
  have h : (B k)ᴴ = siteSpinBlock n v u k.2 k.1 := siteSpinBlock_adjoint ..
  change ((Z * B k)ᴴ * (Z * B k)).trace =
    ((siteSpinBlock n v u k.2 k.1 * Z)ᴴ * (siteSpinBlock n v u k.2 k.1 * Z)).trace
  rw [← h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    show Zᴴ = Z from (collectiveSpin_isHermitian n 2).eq, Matrix.trace_mul_comm]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def spinLevelDensity (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  Real.exp (-β * spinLevelEnergy n u) / thermalPartition (workingHamiltonian n) β
theorem spinLevelDensity_mul_projector (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    thermalDensity (workingHamiltonian n) β * spinLevelProjector n u =
      spinLevelDensity n β u • spinLevelProjector n u := by
  rw [thermalDensity, Matrix.smul_mul, thermalWeight_spinLevelProjector, Complex.coe_smul,
    smul_smul, spinLevelDensity, div_eq_inv_mul]
theorem spinLevelDensity_mul_trace (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    spinLevelDensity n β u * (spinLevelProjector n u).trace.re = spinProbability n β u := by
  have h := congrArg Complex.re (thermalDensity_spinProjector n β u)
  change (thermalDensity _ β * spinLevelProjector n u).trace.re = _ at h
  simpa [spinLevelDensity_mul_projector, Matrix.trace_smul] using h
private noncomputable abbrev hsSq {d : Type*} [Fintype d] (A : Matrix d d ℂ) : ℝ :=
  (Aᴴ * A).trace.re
private theorem sandwich_sq (n : ℕ+) (u v : SpinLevel n) (A : BitObs[(n : ℕ)]) :
    let P := spinLevelProjector n
    ((P v * A * P u)ᴴ * (P v * A * P u)).trace = (P u * Aᴴ * P v * A).trace := by
  intro P
  have hp (i : SpinLevel n) : (P i)ᴴ = P i := (spinProjector_isStarProjection n _).isSelfAdjoint
  have hi (i : SpinLevel n) : P i * P i = P i := by
    rw [spinLevelProjector_mul, if_pos rfl]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp, hp]
  calc
    _ = (P u * Aᴴ * (P v * P v) * A * P u).trace := by simp only [mul_assoc]
    _ = ((P u * P u) * Aᴴ * P v * A).trace := by
      rw [hi, Matrix.trace_mul_comm]
      simp only [mul_assoc]
    _ = _ := by rw [hi]
theorem gibbsKMS_spinBlocks (n : ℕ+) (β : ℝ) (A : BitObs[(n : ℕ)]) :
    let P := spinLevelProjector n
    let b := fun u ↦ Real.exp (-(β / 2) * spinLevelEnergy n u)
    (gibbsKMS (workingHamiltonian n) β A A).re =
      ∑ u, ∑ v, (b u * b v / thermalPartition (workingHamiltonian n) β) *
        ((P v * A * P u)ᴴ * (P v * A * P u)).trace.re := by
  intro P b
  have hW : thermalWeight (workingHamiltonian n) (β / 2) = ∑ u, (b u : ℂ) • P u := by
    rw [thermalWeight, workingHamiltonian_cfc_resolution, sum_doubledSpins_eq_sum_levels]
    rfl
  rw [gibbsKMS, hW]
  simp only [Complex.div_ofReal_re, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
    Finset.sum_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [sandwich_sq]
  dsimp only [P]
  ring
private theorem block_component (n : ℕ+) (ω : ℝ) (u v : SpinLevel n) (J : BitObs[(n : ℕ)]) :
    let P := spinLevelProjector n
    let E := spinLevelEnergy n
    P v * bohrComponent (workingHamiltonian n) (hamiltonians_isHermitian n).2 ω J * P u =
      if E v - E u = ω then P v * J * P u else 0 := by
  classical
  intro P E
  let e := spinLevelEnergyEquiv n
  have hb : bohrComponent (workingHamiltonian n) (hamiltonians_isHermitian n).2 ω J =
      sectorComponent E P J ω := by
    symm
    apply Fintype.sum_equiv (e.prodCongr e)
    rintro ⟨s, t⟩
    simp only [e, P, E, Equiv.prodCongr_apply, Prod.map_apply, spinLevelEnergyEquiv_val,
      workingHamiltonian_eigenspaceProj_level, spinLevelProjector]
  rw [hb, projector_component E P (spinLevelProjector_mul n), Finset.sum_mul,
    Finset.sum_eq_single u]
  · by_cases hf : E v - E u = ω
    · rw [if_pos hf, mul_assoc _ (P u) (P u),
        show P u * P u = P u by rw [spinLevelProjector_mul, if_pos rfl]]
    · simp [hf]
  · intro t _ htu
    by_cases hf : E v - E t = ω
    · rw [if_pos hf, mul_assoc _ (P t) (P u), spinLevelProjector_mul, if_neg htu,
        mul_zero]
    · simp [hf]
  · simp
private theorem block_commutator_component (n : ℕ+) (ω : ℝ) (u v : SpinLevel n)
    (J X : BitObs[(n : ℕ)]) (hX : ∀ s, Commute X (spinLevelProjector n s)) :
    let P := spinLevelProjector n
    let E := spinLevelEnergy n
    let B := bohrComponent (workingHamiltonian n) (hamiltonians_isHermitian n).2 ω J
    P v * (B * X - X * B) * P u =
      if E v - E u = ω then P v * (J * X - X * J) * P u else 0 := by
  intro P E B
  have h (Y : BitObs[(n : ℕ)]) : P v * (Y * X - X * Y) * P u =
      (P v * Y * P u) * X - X * (P v * Y * P u) := by
    have hu : X * P u = P u * X := (hX u).eq
    have hv : P v * X = X * P v := (hX v).eq.symm
    simp only [mul_sub, sub_mul, mul_assoc, hu]
    rw [← mul_assoc (P v) X, hv, mul_assoc]
  rw [h, h, block_component]
  split_ifs
  · rfl
  · simp
private theorem block_weight (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (u v : SpinLevel n) :
    let E := spinLevelEnergy n
    let b := fun w ↦ Real.exp (-(β / 2) * E w)
    let z := thermalPartition (workingHamiltonian n) β
    Real.exp (-β * |E v - E u| / 2) * (b u * b v / z) =
      spinLevelDensity n β u * spinAcceptance β (E v - E u) := by
  intro E b z
  dsimp only [b]
  unfold spinAcceptance spinLevelDensity
  change _ = Real.exp (-β * E u) / z * min 1 (Real.exp (-β * (E v - E u)))
  by_cases h : E u ≤ E v
  · have hex : Real.exp (-β * (E v - E u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (sub_nonneg.mpr h))
    rw [min_eq_right hex, abs_of_nonneg (sub_nonneg.mpr h), ← mul_div_assoc, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  · have hex : 1 ≤ Real.exp (-β * (E v - E u)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ)
        (sub_nonpos.mpr (le_of_not_ge h)))
    rw [min_eq_left hex, mul_one, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),
      ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
theorem workingDavies_spinBlock_energy (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (X : BitObs[(n : ℕ)])
    (hX : ∀ s, Commute X (spinLevelProjector n s)) :
    let P := spinLevelProjector n
    let E := spinLevelEnergy n
    let J := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpin k.1 k.2
    let A := fun k u v ↦ P v * (J k * X - X * J k) * P u
    (gibbsKMS (workingHamiltonian n) β X (-workingDavies n β X)).re =
      (1 / 2 : ℝ) * ∑ k, ∑ u, ∑ v, spinLevelDensity n β u * spinAcceptance β (E v - E u) *
        ((A k u v)ᴴ * A k u v).trace.re := by
  intro P E J A
  let H := workingHamiltonian n
  let hH := (hamiltonians_isHermitian n).2
  let F := bohrFrequencies H hH
  let C := bohrComponent H hH
  let b := fun u ↦ Real.exp (-(β / 2) * E u)
  let G := fun ω u v ↦ Real.exp (-β * |ω| / 2) *
    (b u * b v / thermalPartition H β)
  have hmem (u v : SpinLevel n) : E v - E u ∈ F :=
    Finset.mem_image.mpr ⟨(spinLevelEnergyEquiv n v, spinLevelEnergyEquiv n u),
      Finset.mem_univ _, rfl⟩
  have hex (ω : ℝ) (k : Fin 3 × Fin (n : ℕ)) :
      let B := C ω (J k)
      Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re =
        ∑ u, ∑ v, if E v - E u = ω then G ω u v * hsSq (A k u v) else 0 := by
    intro B
    rw [gibbsKMS_spinBlocks]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hb : P v * (B * X - X * B) * P u = if E v - E u = ω then A k u v else 0 :=
      block_commutator_component n ω u v (J k) X hX
    change _ * (_ * hsSq (P v * (B * X - X * B) * P u)) = _
    rw [hb]
    split_ifs <;> simp [G, b, E, hsSq, H, mul_assoc]
  rw [show workingDavies n β X = _ from daviesLinearMap_apply H hH J β X,
    daviesEnergy_eq H hH J (Equiv.refl _) (fun k ↦ (siteSpin_isHermitian _ _).eq.symm) hβ]
  change (1 / 2 : ℝ) * (∑ ω ∈ F, ∑ k, _) = _
  congr 1
  change (∑ ω ∈ F, ∑ k, Real.exp (-β * |ω| / 2) *
    (gibbsKMS H β (C ω (J k) * X - X * C ω (J k)) (C ω (J k) * X - X * C ω (J k))).re) = _
  dsimp only at hex
  simp_rw [hex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_ite_eq _ _ _, if_pos (hmem u v)]
  rw [show G (E v - E u) u v = _ from block_weight n hβ u v]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped ComplexOrder
section
noncomputable def rankOneBlockContribution (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ)
    (u v : SpinLevel n) : ℝ :=
  let P := spinLevelProjector n
  let X := projectedMagnetization n o
  let δ := spinLevelEnergy n v - spinLevelEnergy n u
  (1 / 2 : ℝ) * spinLevelDensity n β u * spinAcceptance β δ *
    ∑ k : Fin 3 × Fin (n : ℕ), let J := siteSpin k.1 k.2
      let A := P v * (J * X - X * J) * P u
      (Aᴴ * A).trace.re
theorem rankOneBlockContribution_nonneg (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ)
    (u v : SpinLevel n) : 0 ≤ rankOneBlockContribution n β o u v := by
  unfold rankOneBlockContribution spinLevelDensity spinAcceptance
  apply mul_nonneg
  · have h := thermalPartition_pos (hamiltonians_isHermitian n).2 β
    positivity
  · apply Finset.sum_nonneg
    intro k _
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
theorem spinLevelProjector_commute_z (n : ℕ+) (u : SpinLevel n) :
    Commute (spinLevelProjector n u) (collectiveSpin n 2) := by
  rw [spinLevelProjector_cfc]
  exact cfc_workingHamiltonian_commute_collectiveSpin n 2 _
theorem projectedMagnetization_mul_projector (n : ℕ+) (o : SpinLevel n → ℂ) (u : SpinLevel n) :
    projectedMagnetization n o * spinLevelProjector n u =
      o u • (spinLevelProjector n u * collectiveSpin n 2) := by
  simp only [projectedMagnetization, Finset.sum_mul, Matrix.smul_mul, mul_assoc,
    ← (spinLevelProjector_commute_z n u).eq, ← mul_assoc _ (spinLevelProjector n u),
    spinLevelProjector_mul, ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
theorem projector_mul_projectedMagnetization (n : ℕ+) (o : SpinLevel n → ℂ) (u : SpinLevel n) :
    spinLevelProjector n u * projectedMagnetization n o =
      o u • (spinLevelProjector n u * collectiveSpin n 2) := by
  simp only [projectedMagnetization, Finset.mul_sum, Matrix.mul_smul, ← mul_assoc,
    spinLevelProjector_mul, ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
theorem projectedMagnetization_energy_eq_sum (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (o : SpinLevel n → ℂ) :
    let H := workingHamiltonian n
    let X := projectedMagnetization n o
    (gibbsKMS H β X (-workingDavies n β X)).re =
      ∑ u, ∑ v, rankOneBlockContribution n β o u v := by
  intro H X
  have hc (u : SpinLevel n) : Commute X (spinLevelProjector n u) :=
    (projectedMagnetization_mul_projector n o u).trans
      (projector_mul_projectedMagnetization n o u).symm
  rw [workingDavies_spinBlock_energy n hβ X hc]
  simp only [rankOneBlockContribution, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
private theorem weighted_square {d : Type*} [Fintype d] (Y Z : Matrix d d ℂ) (hZ : Zᴴ = Z)
    (x y : ℂ) :
    let A := Y * Z
    let B := Z * Y
    let T := spinAdjoint Z Y
    let c := ((starRingEnd ℂ) x * y + (starRingEnd ℂ) y * x) / 2
    ((x • A - y • B)ᴴ * (x • A - y • B)).trace =
      ((starRingEnd ℂ) x * x - c) * (Aᴴ * A).trace +
      ((starRingEnd ℂ) y * y - c) * (Bᴴ * B).trace + c * (Tᴴ * T).trace := by
  intro A B T c
  have h : (Aᴴ * B).trace = (Bᴴ * A).trace := by
    simp only [A, B, Matrix.conjTranspose_mul, hZ, mul_assoc]
    rw [← Matrix.trace_mul_cycle' (Yᴴ) (Z * Y) Z, mul_assoc Z Y Z]
  change _ = _ + c * ((B - A)ᴴ * (B - A)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, sub_mul, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.star_def, h, c]
  ring
private theorem rankOne_local_comm (n : ℕ+) (o : SpinLevel n → ℂ) (u v : SpinLevel n)
    (i : Fin (n : ℕ)) (a : Fin 3) :
    let P := spinLevelProjector n
    let Z := collectiveSpin n 2
    let B := siteSpinBlock n u v i a
    let X := projectedMagnetization n o
    P v * (siteSpin a i * X - X * siteSpin a i) * P u = o u • (B * Z) - o v • (Z * B) := by
  intro P Z B X
  let J := siteSpin a i
  calc
    _ = P v * J * (X * P u) - (P v * X) * J * P u := by dsimp [J]; noncomm_ring
    _ = _ := by
      rw [projectedMagnetization_mul_projector n o u, projector_mul_projectedMagnetization n o v]
      have hz : Z * P v = P v * Z := (spinLevelProjector_commute_z n v).eq.symm
      change _ = o u • ((P v * J * P u) * Z) - o v • (Z * (P v * J * P u))
      simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
      rw [← mul_assoc Z (P v), hz, mul_assoc]
private theorem total_block_comm_z (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    let D := fun k ↦ spinAdjoint (collectiveSpin n 2) (B k)
    ∑ k, ((D k)ᴴ * D k).trace = (2 / 3 : ℂ) * radialTransitionMass n u v := by
  intro B D
  rw [← siteSpinBlock_total_trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a i ↦
    ((siteSpinBlock n u v i a)ᴴ * siteSpinBlock n u v i a).trace), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ siteSpinBlock_comm_z_trace n u v i
private theorem average_conj_mul (x y : ℂ) :
    ((starRingEnd ℂ) x * y + (starRingEnd ℂ) y * x) / 2 = (((starRingEnd ℂ) x * y).re : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
theorem rankOne_block_trace (n : ℕ+) (o : SpinLevel n → ℂ) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    let Z := collectiveSpin n 2
    let A := fun k ↦ o u • (B k * Z) - o v • (Z * B k)
    let s := (twiceSectorSpin n u : ℝ) / 2
    let t := (twiceSectorSpin n v : ℝ) / 2
    let cross := ((starRingEnd ℂ) (o u) * o v).re
    ∑ k, ((A k)ᴴ * A k).trace = radialTransitionMass n u v / 3 *
      ((s*(s+1)*‖o u‖^2 + t*(t+1)*‖o v‖^2 - (s*(s+1)+t*(t+1)-2)*cross : ℝ) : ℂ) := by
  intro B Z A s t cross
  let c : ℂ := ((starRingEnd ℂ) (o u) * o v + (starRingEnd ℂ) (o v) * o u) / 2
  have h (k) := weighted_square (B k) Z (collectiveSpin_isHermitian n 2).eq (o u) (o v)
  dsimp only at h
  dsimp only [A]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, siteSpinBlock_source_z_sq n u v,
    siteSpinBlock_target_z_sq n u v, total_block_comm_z n u v, average_conj_mul]
  have hnorm (z : ℂ) : (starRingEnd ℂ) z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rw [hnorm, hnorm]
  dsimp only [s,t,cross]
  push_cast
  ring
theorem rankOneBlockContribution_eq (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ) (u v : SpinLevel n) :
    let s := (twiceSectorSpin n u : ℝ) / 2
    let t := (twiceSectorSpin n v : ℝ) / 2
    let cross := ((starRingEnd ℂ) (o u) * o v).re
    rankOneBlockContribution n β o u v =
      spinProbability n β u * spinAcceptance β (spinLevelEnergy n v - spinLevelEnergy n u) *
        spinProposalCoefficient n v u / 6 *
          (s*(s+1)*‖o u‖^2 + t*(t+1)*‖o v‖^2 - (s*(s+1)+t*(t+1)-2)*cross) := by
  intro s t cross
  unfold rankOneBlockContribution
  simp_rw [rankOne_local_comm n o u v]
  rw [← Complex.re_sum, rankOne_block_trace n o u v]
  let w := s*(s+1)*‖o u‖^2 + t*(t+1)*‖o v‖^2 - (s*(s+1)+t*(t+1)-2)*cross
  change _ * _ * _ * (radialTransitionMass n u v / 3 * (w : ℂ)).re =
    spinProbability n β u * _ * _ / 6 * w
  have hdiv : (radialTransitionMass n u v / 3).re = (radialTransitionMass n u v).re / 3 :=
    Complex.div_ofReal_re _ (3 : ℝ)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hdiv,
    ← spinLevelDensity_mul_trace n β u]
  simp only [radialTransitionMass, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
private theorem jump_eq_weighted_proposal (n : ℕ+) (β : ℝ) (u v : SpinLevel n) (he : v ≠ u) :
    spinAcceptance β (spinLevelEnergy n v - spinLevelEnergy n u) * spinProposalCoefficient n v u =
      spinJumpRate n β v u := by
  simp [spinProposalCoefficient, he, spinJumpRate, spinLevelEnergy, spinAcceptance, mul_comm]
theorem rankOneBlockContribution_diag_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (o : SpinLevel n → ℂ) (u : SpinLevel n) (h₀ : twiceSectorSpin n u = 0 → o u = 0) :
    (n : ℝ) / 12 * Real.exp (-β) * spinProbability n β u * ‖o u‖ ^ 2 ≤
      rankOneBlockContribution n β o u u := by
  by_cases hz : twiceSectorSpin n u = 0
  · simp [h₀ hz, rankOneBlockContribution_nonneg]
  rw [rankOneBlockContribution_eq]
  simp only [sub_self, spinAcceptance, mul_zero, Real.exp_zero, min_self, mul_one,
    spinProposalCoefficient, ite_true, if_neg hz]
  have hn (x : ℂ) : ((starRingEnd ℂ) x * x).re = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hn]
  let s := (twiceSectorSpin n u : ℝ) / 2
  have hid : s*(s+1)*‖o u‖^2 + s*(s+1)*‖o u‖^2 -
      (s*(s+1) + s*(s+1) - 2) * ‖o u‖^2 = 2 * ‖o u‖^2 := by ring
  rw [hid]
  have hh : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)
  have hp := (spinProbability_pos n β u).le
  calc
    _ ≤ (n : ℝ) / 12 * 1 * spinProbability n β u * ‖o u‖^2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hp (sq_nonneg ‖o u‖)]
private theorem adjacent_square (s : ℝ) (x y : ℂ) :
    s*(s+1)*‖x‖^2 + (s-1)*s*‖y‖^2 -
        (s*(s+1)+(s-1)*s-2) * ((starRingEnd ℂ) x * y).re =
      ((s^2-1)*‖x-y‖^2 + ‖(s+1 : ℝ) • x - (s-1 : ℝ) • y‖^2) / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring
theorem rankOneBlockContribution_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (o : SpinLevel n → ℂ) (e : Fin ((n : ℕ) / 2))
    (hs : 1 ≤ (twiceSectorSpin n e.castSucc : ℝ) / 2) :
    let s := (twiceSectorSpin n e.castSucc : ℝ) / 2
    (n : ℝ) / 144 * Real.exp (-β) * spinProbability n β e.castSucc *
      (s^2-1) * ‖o e.castSucc - o e.succ‖^2 ≤ rankOneBlockContribution n β o e.castSucc e.succ := by
  intro s
  let u := e.castSucc
  let v := e.succ
  have hv : v.val = u.val + 1 := rfl
  have he : v ≠ u := by intro h; have hh := congrArg Fin.val h; omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  have ht : (twiceSectorSpin n v : ℝ) / 2 = s - 1 := by
    change _ = (twiceSectorSpin n u : ℝ) / 2 - 1
    rw [hj]
    push_cast
    ring
  have hrate := spinRate_down_lower n hβ v u hv
  rw [spinRate, if_neg he, sub_zero] at hrate
  let d := (s^2-1) * ‖o u-o v‖^2
  let r := spinJumpRate n β v u
  change 1 ≤ s at hs
  have hd : 0 ≤ d := mul_nonneg (by nlinarith [sq_nonneg (s-1)]) (sq_nonneg _)
  have hp := (spinProbability_pos n β u).le
  have hr := spinJumpRate_nonneg n β v u
  change _ ≤ rankOneBlockContribution n β o u v
  rw [rankOneBlockContribution_eq, ht]
  change _ ≤ spinProbability n β u * _ * _ / 6 *
    (s*(s+1)*‖o u‖^2+(s-1)*(s-1+1)*‖o v‖^2-
      (s*(s+1)+(s-1)*(s-1+1)-2)*_)
  rw [show s-1+1 = s by ring, adjacent_square, mul_assoc (spinProbability n β u),
    jump_eq_weighted_proposal n β u v he]
  calc
    _ = spinProbability n β u * (((n : ℝ) * Real.exp (-β) / 12) * d) / 12 := by
      dsimp [d, u, v]
      ring
    _ ≤ spinProbability n β u * (r * d) / 12 := by gcongr
    _ ≤ _ := by
      change _ ≤ spinProbability n β u * r / 6 *
        ((d + ‖(s+1 : ℝ) • o u - (s-1 : ℝ) • o v‖^2) / 2)
      nlinarith [mul_nonneg (mul_nonneg hp hr) (sq_nonneg ‖(s+1 : ℝ) • o u - (s-1 : ℝ) • o v‖)]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
theorem upper_edge_spin_ge_one (n : ℕ+) (e : Fin ((n : ℕ) / 2)) :
    1 ≤ (twiceSectorSpin n e.castSucc : ℝ) / 2 := by
  have h := twiceSectorSpin_add n e.castSucc
  change 2 * e.val + _ = _ at h
  have he := e.isLt
  have hh : 2 ≤ twiceSectorSpin n e.castSucc := by omega
  linarith only [show (2 : ℝ) ≤ twiceSectorSpin n e.castSucc by exact_mod_cast hh]
noncomputable def spinCoefficientFullGradient (n : ℕ+) (β : ℝ)
    (o : SpinLevel n → ℂ) : ℝ :=
  ∑ e : Fin ((n : ℕ) / 2), let s := (twiceSectorSpin n e.castSucc : ℝ) / 2
    spinProbability n β e.castSucc * (s ^ 2 - 1) * ‖o e.castSucc - o e.succ‖ ^ 2
theorem spinCoefficient_energy_of_blocks (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ)
    (B : SpinLevel n → SpinLevel n → ℝ) (hB : ∀ u v, 0 ≤ B u v)
    (hdiag : ∀ u, (n : ℝ) / 12 * Real.exp (-β) * spinProbability n β u * ‖o u‖ ^ 2 ≤ B u u)
    (hedge : ∀ e : Fin ((n : ℕ) / 2), let s := (twiceSectorSpin n e.castSucc : ℝ) / 2
      1 ≤ s → (n : ℝ) / 144 * Real.exp (-β) * spinProbability n β e.castSucc *
        (s ^ 2 - 1) * ‖o e.castSucc - o e.succ‖ ^ 2 ≤ B e.castSucc e.succ) :
    (n : ℝ) / 144 * Real.exp (-β) * (spinCoefficientMass n β o + spinCoefficientFullGradient n β o)
      ≤ ∑ u, ∑ v, B u v := by
  let c := (n : ℝ) / 144 * Real.exp (-β)
  let f (u : SpinLevel n) := spinProbability n β u * ‖o u‖ ^ 2
  let g (e : Fin ((n : ℕ) / 2)) := let s := (twiceSectorSpin n e.castSucc : ℝ) / 2
    spinProbability n β e.castSucc * (s ^ 2 - 1) * ‖o e.castSucc - o e.succ‖ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hf (u : SpinLevel n) : 0 ≤ f u := mul_nonneg (spinProbability_pos ..).le (sq_nonneg _)
  have hd (u : SpinLevel n) : c * f u ≤ B u u := by
    have he : (n : ℝ) / 12 * Real.exp (-β) * spinProbability n β u * ‖o u‖ ^ 2 =
        12 * c * f u := by dsimp [c, f]; ring
    have hh := hdiag u
    rw [he] at hh
    nlinarith only [hh, mul_nonneg hc.le (hf u)]
  have he (e : Fin ((n : ℕ) / 2)) : c * g e ≤ B e.castSucc e.succ := by
    have h := hedge e (upper_edge_spin_ge_one n e)
    dsimp only [c, g]
    linear_combination h
  let N := (n : ℕ) / 2
  have hrow (e : Fin N) : c * f e.castSucc + c * g e ≤ ∑ v, B e.castSucc v := by
    have hne : e.castSucc ≠ e.succ := fun h ↦ by
      have hh := congrArg Fin.val h
      change e.val = e.val + 1 at hh
      omega
    have hh := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({e.castSucc, e.succ} : Finset (Fin (N + 1)))) (fun v _ _ ↦ hB e.castSucc v)
    rw [sum_pair hne] at hh
    exact (add_le_add (hd e.castSucc) (he e)).trans hh
  have hlast : c * f (Fin.last N) ≤ ∑ v, B (Fin.last N) v :=
    (hd _).trans (single_le_sum (fun v _ ↦ hB _ v) (mem_univ _))
  change c * ((∑ u, f u) + ∑ e, g e) ≤ _
  rw [mul_add, mul_sum, mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun u ↦ ∑ v, _)]
  have hh := sum_le_sum (s := univ) (fun e _ ↦ hrow e)
  rw [sum_add_distrib] at hh
  linarith only [hh, hlast]
theorem projectedMagnetization_energy_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (o : SpinLevel n → ℂ) (h₀ : ∀ u, twiceSectorSpin n u = 0 → o u = 0) :
    let O := projectedMagnetization n o
    (n : ℝ) / 144 * Real.exp (-β) * (spinCoefficientMass n β o + spinCoefficientFullGradient n β o)
      ≤ (gibbsKMS (workingHamiltonian n) β O (-(workingDavies n β O))).re := by
  dsimp only
  rw [projectedMagnetization_energy_eq_sum n hβ o]
  exact spinCoefficient_energy_of_blocks n β o _ (rankOneBlockContribution_nonneg n β o)
    (fun u ↦ rankOneBlockContribution_diag_lower n hβ o u (h₀ u))
    (fun e hs ↦ rankOneBlockContribution_down_lower n hβ o e hs)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinEdgeCapacity (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) : ℝ :=
  spinProbability n β i.castSucc * spinRate n β i.succ i.castSucc
theorem spinProbability_detailed_balance (n : ℕ+) (β : ℝ) (u v : SpinLevel n) :
    spinProbability n β u * spinRate n β v u = spinProbability n β v * spinRate n β u v := by
  unfold spinProbability
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, spinRate_detailed_balance]
theorem spinEdgeCapacity_pos (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (i : Fin ((n : ℕ) / 2)) :
    0 < spinEdgeCapacity n β i :=
  mul_pos (spinProbability_pos ..)
    (lt_of_lt_of_le (by positivity) (spinRate_down_lower n hβ i.succ i.castSucc rfl))
theorem spinEdgeCapacity_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (i : Fin ((n : ℕ) / 2)),
      c * n / spinCDFWidth n β 1 *
        min (∑ u ∈ Iic i.castSucc, spinProbability n β u)
          (∑ u ∈ Ici i.succ, spinProbability n β u) ≤
      spinEdgeCapacity n β i := by
  obtain ⟨C, hC, htail⟩ := spinProbability_cumulative_bound β
  refine ⟨Real.exp (-β) / (12 * C), by positivity, fun n i ↦ ?_⟩
  let p := spinProbability n β
  let m := i.castSucc
  let l := ∑ u ∈ Iic m, p u
  let r := ∑ u ∈ Ici i.succ, p u
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hwC : spinCDFWidth n β C = C * w := by simp [spinCDFWidth, w]
  have hr : r ≤ ∑ u ∈ Ici m, p u := by
    apply sum_le_sum_of_subset_of_nonneg (Ici_subset_Ici.mpr (Fin.castSucc_le_succ i))
    exact fun j _ _ ↦ (spinProbability_pos n β j).le
  have hcut : min l r ≤ C * w * p m :=
    (min_comm l r).le.trans ((min_le_min_right _ hr).trans (hwC ▸ htail n m))
  have hscale : 0 ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w := by positivity
  calc
    _ ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w * (C * w * p m) :=
      mul_le_mul_of_nonneg_left hcut hscale
    _ = p m * ((n : ℝ) * Real.exp (-β) / 12) := by field_simp
    _ ≤ spinEdgeCapacity n β i :=
      mul_le_mul_of_nonneg_left (spinRate_down_lower n hβ _ _ rfl) (spinProbability_pos ..).le
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
private def edgeIndicator {N : ℕ} (i : Fin N) (x : Fin (N + 1)) : ℝ :=
  if i.castSucc < x then 1 else 0
private theorem path_telescope {N : ℕ} (g : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    ∑ i, edgeIndicator i x * (g i.succ - g i.castSucc) = g x - g 0 := by
  induction x using Fin.induction with
  | zero => simp [edgeIndicator]
  | succ i ih =>
    have hstep (j : Fin N) : edgeIndicator j i.succ = edgeIndicator j i.castSucc +
        if j = i then 1 else 0 := by
      simp only [edgeIndicator, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [hstep, add_mul, sum_add_distrib]
    rw [ih]
    simp [ite_mul]
private theorem path_partition {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    (∑ u ∈ Iic i.castSucc, p u) + (∑ u ∈ Ici i.succ, p u) = ∑ u, p u := by
  rw [← sum_union]
  · congr 1
    ext u
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    change u.val ≤ i.val ∨ i.val + 1 ≤ u.val
    omega
  · apply disjoint_left.mpr
    intro u hl hr
    have h₁ := mem_Iic.mp hl
    have h₂ := mem_Ici.mp hr
    exact (not_le_of_gt Fin.castSucc_lt_succ) (h₂.trans h₁)
private theorem path_median {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) :
    ∃ m : Fin (N + 1), ∀ i : Fin N,
      (i.castSucc < m →
        ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc →
        ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u) := by
  classical
  let A := univ.filter fun x : Fin (N + 1) ↦ 1 / 2 ≤ ∑ u ∈ Iic x, p u
  have hlast : (Iic (Fin.last N)) = univ := by ext u; simp [Fin.le_last]
  have hA : A.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, by rw [hlast, hnorm]; norm_num⟩⟩
  let m := A.min' hA
  have hm : 1 / 2 ≤ ∑ u ∈ Iic m, p u := (mem_filter.mp (A.min'_mem hA)).2
  refine ⟨m, fun i ↦ ?_⟩
  have hpart := (path_partition p i).trans hnorm
  constructor
  · intro hlt
    have hn : i.castSucc ∉ A := fun h ↦ hlt.not_ge (A.min'_le _ h)
    have hh : ∑ u ∈ Iic i.castSucc, p u < 1 / 2 :=
      lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith
  · intro hle
    have hh := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hle) (fun u _ _ ↦ hp u)
    linarith only [hh, hpart, hm]
private theorem path_anchored_sum {N : ℕ} (p g : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ x, p x * (g x - g m) =
      ∑ i : Fin N, (∑ x, p x * (edgeIndicator i x - edgeIndicator i m)) *
        (g i.succ - g i.castSucc) := by
  calc
    _ = ∑ x, ∑ i : Fin N, p x * (edgeIndicator i x - edgeIndicator i m) *
        (g i.succ - g i.castSucc) := by
      apply sum_congr rfl
      intro x _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, path_telescope]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]
private theorem path_coefficient {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) (m : Fin (N + 1)) (i : Fin N)
    (hm : (i.castSucc < m → ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc → ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u)) :
    |∑ x, p x * (edgeIndicator i x - edgeIndicator i m)| =
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := by
  have hset : univ.filter (fun x : Fin (N + 1) ↦ i.castSucc < x) = Ici i.succ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    change i.val < x.val ↔ i.val + 1 ≤ x.val
    omega
  have hright : (∑ x, p x * edgeIndicator i x) = ∑ u ∈ Ici i.succ, p u := by
    simp only [edgeIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hright, hnorm]
  have hpart := (path_partition p i).trans hnorm
  rcases lt_or_ge i.castSucc m with h | h
  · rw [edgeIndicator, if_pos h, one_mul, min_eq_left (hm.1 h)]
    have hh := sum_nonneg (s := Iic i.castSucc) (fun u _ ↦ hp u)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [edgeIndicator, if_neg (not_lt_of_ge h), mul_zero, sub_zero,
      abs_of_nonneg (sum_nonneg fun u _ ↦ hp u), min_eq_right (hm.2 h)]
theorem path_dirichlet_cheeger {N : ℕ} (p : Fin (N + 1) → ℝ) (c : Fin N → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hnorm : ∑ u, p u = 1) (hc : ∀ i, 0 ≤ c i)
    {Φ B : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hcut : ∀ i : Fin N, Φ * min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) ≤ c i)
    (hdeg : ∀ u : Fin (N + 1),
      (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) ≤ B * p u)
    (f : Fin (N + 1) → ℝ) :
    Φ ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * B * ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2 := by
  obtain ⟨m, hm⟩ := path_median hp hnorm
  let g := fun u ↦ f u - f m
  let S := ∑ u, p u * (g u) ^ 2
  let E := ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2
  let K (i : Fin N) := ∑ x, p x * (edgeIndicator i x - edgeIndicator i m)
  let d (i : Fin N) := g i.succ - g i.castSucc
  let b (i : Fin N) := g i.succ + g i.castSucc
  have hS : 0 ≤ S := sum_nonneg fun u _ ↦ mul_nonneg (hp u) (sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have he : (∑ i, c i * (d i) ^ 2) = E := by
    dsimp [E, d, g]
    simp only [sub_sub_sub_cancel_right]
  have hrepr : S = ∑ i, K i * (d i * b i) := by
    have h := path_anchored_sum p (fun x ↦ (g x) ^ 2) m
    have h0 : g m = 0 := sub_self _
    have hadd (i : Fin N) : g i.succ ^ 2 - g i.castSucc ^ 2 = d i * b i := by
      dsimp [d, b]
      ring
    simpa only [h0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
      hadd, S, K] using h
  have hL : Φ * S ≤ ∑ i, c i * |d i| * |b i| := by
    rw [hrepr, mul_sum]
    apply sum_le_sum
    intro i _
    have kk := (path_coefficient hp hnorm m i (hm i))
    have hi : Φ * |K i| ≤ c i := by dsimp only [K]; rw [kk]; exact hcut i
    calc
      _ ≤ Φ * |K i * (d i * b i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦ
      _ = (Φ * |K i|) * (|d i| * |b i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ c i * |d i| * |b i| := by
        rw [mul_assoc (c i)]
        exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumB : (∑ i, c i * b i ^ 2) ≤ 2 * B * S := by
    have hpoint (i : Fin N) : b i ^ 2 ≤ 2 * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      dsimp [b]
      nlinarith only [sq_nonneg (g i.succ - g i.castSucc)]
    have hid (i : Fin N) :
        (∑ u, (if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2) =
          c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      have hf (u : Fin (N + 1)) : (if u = i.castSucc ∨ u = i.succ then c i else 0) =
          (if u = i.castSucc then c i else 0) + (if u = i.succ then c i else 0) := by
        have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
        by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
      simp only [hf, add_mul, ite_mul, zero_mul, sum_add_distrib]
      simp [mul_add]
    calc
      _ ≤ ∑ i, 2 * (c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hc i)]
      _ = 2 * ∑ u, (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2 := by
        rw [← mul_sum]
        simp_rw [← hid, sum_mul]
        rw [sum_comm]
      _ ≤ 2 * ∑ u, B * p u * (g u) ^ 2 := by
        gcongr with u
        exact hdeg u
      _ = _ := by dsimp only [S]; simp only [mul_assoc, mul_sum]
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
    (r := fun i ↦ c i * |d i| * |b i|) (f := fun i ↦ c i * (d i) ^ 2)
    (g := fun i ↦ c i * (b i) ^ 2) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)) (by
      intro i _
      apply le_of_eq
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring)
  rw [he] at hCS
  have hfin : Φ ^ 2 * S ≤ 2 * B * E := by
    rcases hS.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (Φ * S) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hΦ hS) hL 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB hE
      _ = _ := by ring
  have hvar : (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤ S := by
    let μ := ∑ v, p v * f v
    have hh (a : ℝ) : ∑ u, p u * (f u - a) ^ 2 =
        (∑ u, p u * (f u) ^ 2) - 2 * a * μ + a ^ 2 := by
      have heq (u) : p u * (f u - a) ^ 2 =
          p u * (f u) ^ 2 - (2 * a) * (p u * f u) + a ^ 2 * p u := by ring
      simp only [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, mul_one, μ]
    change (∑ u, p u * (f u - μ) ^ 2) ≤ ∑ u, p u * (f u - f m) ^ 2
    rw [hh, hh]
    nlinarith only [sq_nonneg (μ - f m)]
  exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg Φ)).trans hfin
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinChainVariance (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) : ℝ :=
  ∑ u, spinProbability n β u * (f u - ∑ v, spinProbability n β v * f v) ^ 2
noncomputable def spinChainEnergy (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) : ℝ :=
  ∑ i, spinEdgeCapacity n β i * (f i.succ - f i.castSucc) ^ 2
private theorem capacity_jump (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) :
    spinProbability n β i.castSucc * spinJumpRate n β i.succ i.castSucc = spinEdgeCapacity n β i ∧
    spinProbability n β i.succ * spinJumpRate n β i.castSucc i.succ = spinEdgeCapacity n β i := by
  have hne : i.succ ≠ i.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
  constructor
  · simp [spinEdgeCapacity, spinRate_eq_jump_sub_exit, hne]
  · rw [spinEdgeCapacity, spinProbability_detailed_balance, spinRate_eq_jump_sub_exit]
    simp [hne.symm]
theorem spinEdgeCapacity_le_endpoints (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) :
    spinEdgeCapacity n β i ≤ (n : ℝ) * spinProbability n β i.castSucc ∧
      spinEdgeCapacity n β i ≤ (n : ℝ) * spinProbability n β i.succ := by
  have h := capacity_jump n β i
  constructor
  · rw [← h.1, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (spinJumpRate_le_size ..) (spinProbability_pos ..).le
  · rw [← h.2, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (spinJumpRate_le_size ..) (spinProbability_pos ..).le
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
private theorem spin_total_edge_capacity_le (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    (∑ i : Fin ((n : ℕ) / 2), if u = i.castSucc ∨ u = i.succ then spinEdgeCapacity n β i else 0) ≤
      (2 * n) * spinProbability n β u := by
  let w := spinEdgeCapacity n β
  let p := spinProbability n β
  have split (i : Fin ((n : ℕ) / 2)) : (if u = i.castSucc ∨ u = i.succ then w i else 0) =
      (if u = i.castSucc then w i else 0) + (if u = i.succ then w i else 0) := by
    have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
    by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
  have h₁ : (∑ i : Fin ((n : ℕ) / 2), if u = i.castSucc then w i else 0) ≤ n * p u := by
    by_cases h : ∃ i : Fin ((n : ℕ) / 2), u = i.castSucc
    · obtain ⟨i, rfl⟩ := h
      simpa using (spinEdgeCapacity_le_endpoints n β i).1
    · push Not at h
      simpa only [if_neg (h _), sum_const_zero] using
        (show (0 : ℝ) ≤ n * p u from mul_nonneg (by positivity) (spinProbability_pos ..).le)
  have h₂ : (∑ i : Fin ((n : ℕ) / 2), if u = i.succ then w i else 0) ≤ n * p u := by
    by_cases h : ∃ i : Fin ((n : ℕ) / 2), u = i.succ
    · obtain ⟨i, rfl⟩ := h
      simpa using (spinEdgeCapacity_le_endpoints n β i).2
    · push Not at h
      simpa only [if_neg (h _), sum_const_zero] using
        (show (0 : ℝ) ≤ n * p u from mul_nonneg (by positivity) (spinProbability_pos ..).le)
  change (∑ i : Fin ((n : ℕ) / 2), if u = i.castSucc ∨ u = i.succ then w i else 0) ≤ 2 * n * p u
  simp only [split, sum_add_distrib]
  linarith only [h₁, h₂]
private theorem spin_width_square (n : ℕ+) (β : ℝ) :
    (spinCDFWidth n β 1) ^ 2 = (n : ℝ) * (if β = 2 then Real.sqrt n else 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  unfold spinCDFWidth
  split_ifs with h <;> simp only [one_mul, mul_one]
  · rw [← Real.rpow_mul_natCast hn.le, Real.sqrt_eq_rpow,
      show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn.ne']
    ring
  · rw [← Real.rpow_mul_natCast hn.le]
    norm_num
theorem spinChain_poincare_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (f : SpinLevel n → ℝ),
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) * spinChainVariance n β f ≤
        spinChainEnergy n β f := by
  obtain ⟨a, ha, hcut⟩ := spinEdgeCapacity_lower hβ
  refine ⟨a ^ 2 / 4, by positivity, fun n f ↦ ?_⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hh := path_dirichlet_cheeger (spinProbability n β) (spinEdgeCapacity n β)
    (fun _ ↦ (spinProbability_pos ..).le) (spinProbability_sum n β)
    (fun _ ↦ (spinEdgeCapacity_pos n hβ _).le) (by positivity : 0 ≤ a * (n : ℝ) / w)
    (by positivity : 0 ≤ 2 * (n : ℝ)) (hcut n) (spin_total_edge_capacity_le n β) f
  change (a * (n : ℝ) / w) ^ 2 * spinChainVariance n β f ≤
    2 * (2 * (n : ℝ)) * spinChainEnergy n β f at hh
  have he : (a * (n : ℝ) / w) ^ 2 / (4 * (n : ℝ)) =
      a ^ 2 / 4 * (if β = 2 then (Real.sqrt n)⁻¹ else 1) := by
    rw [div_pow, show w ^ 2 = _ from spin_width_square n β]
    split_ifs <;> field_simp
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hh]
end
end Papers.arxiv_2607_21798
end
section
namespace PhaseDiagram
open Finset Papers.arxiv_2607_21798
private theorem variance_add_mean {ι : Type*} [Fintype ι] (p g : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    ∑ i, p i * g i ^ 2 =
      (∑ i, p i * (g i - ∑ j, p j * g j)^2) + (∑ j, p j * g j)^2 := by
  let m := ∑ j, p j * g j
  change _ = (∑ i, p i * (g i-m)^2) + m^2
  have hx i : p i * (g i-m)^2 =
      p i * g i^2 - (p i * g i)*(2*m) + p i*m^2 := by ring
  simp_rw [hx, sum_add_distrib, sum_sub_distrib, ←sum_mul, hp, one_mul]
  change _ = _ - m*(2*m) + m^2 + m^2
  ring
private theorem edge_norm_estimate (s : ℝ) (hs : 1 ≤ s) (a b : ℂ) :
    ((s-1)*‖b‖ - s*‖a‖)^2 ≤ 2*((s^2-1)*‖a-b‖^2+‖a‖^2) := by
  have h := abs_norm_sub_norm_le a b
  rw [abs_le] at h
  have hk : (s-1)^2 ≤ s^2-1 := by nlinarith
  have hab : (‖a‖-‖b‖)^2 ≤ ‖a-b‖^2 := sq_le_sq' h.1 h.2
  have hmain := mul_le_mul hk hab (sq_nonneg _) (by nlinarith : 0 ≤ s^2-1)
  nlinarith only [hmain,sq_nonneg ((s-1)*(‖a‖-‖b‖)-‖a‖)]
theorem spinChainEnergy_norm_le (n : ℕ+) (β : ℝ) (o : SpinLevel n → ℂ) :
    let s (u : SpinLevel n) := (twiceSectorSpin n u : ℝ)/2
    spinChainEnergy n β (fun u => s u * ‖o u‖) ≤
      2*(n:ℝ)*(spinCoefficientMass n β o + spinCoefficientFullGradient n β o) := by
  intro s
  let p := spinProbability n β
  let M (u : SpinLevel n) := p u * ‖o u‖^2
  let G (e : Fin ((n:ℕ)/2)) := p e.castSucc * (s e.castSucc^2-1) * ‖o e.castSucc-o e.succ‖^2
  have hEdge (e : Fin ((n:ℕ)/2)) :
      spinEdgeCapacity n β e * (s e.succ * ‖o e.succ‖ - s e.castSucc * ‖o e.castSucc‖)^2 ≤
        2*(n:ℝ)*(M e.castSucc+G e) := by
    have hi := twiceSectorSpin_add n e.castSucc
    have hj := twiceSectorSpin_add n e.succ
    have hstep : twiceSectorSpin n e.succ + 2 = twiceSectorSpin n e.castSucc := by
      simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
    have hstepR : s e.succ = s e.castSucc - 1 := by
      dsimp [s]; have he : (twiceSectorSpin n e.succ:ℝ)+2 = twiceSectorSpin n e.castSucc := by exact_mod_cast hstep
      linarith
    have hs : 1 ≤ s e.castSucc := by
      have : 0 ≤ s e.succ := by dsimp [s]; positivity
      linarith
    rw [hstepR]
    calc
      _ ≤ (n:ℝ)*p e.castSucc * _ :=
        mul_le_mul_of_nonneg_right (spinEdgeCapacity_le_endpoints n β e).1 (sq_nonneg _)
      _ ≤ _ := by
        have hx := mul_le_mul_of_nonneg_left (edge_norm_estimate _ hs (o e.castSucc) (o e.succ))
          (mul_nonneg (Nat.cast_nonneg (n:ℕ)) (spinProbability_pos n β e.castSucc).le)
        dsimp only [M,G,p] at *
        linarith only [hx]
  have hm : ∑ e : Fin ((n:ℕ)/2), M e.castSucc ≤ ∑ u, M u := by
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (mul_nonneg (spinProbability_pos ..).le (sq_nonneg _))
  change (∑ e, _) ≤ 2*(n:ℝ)*((∑ u, M u) + ∑ e, G e)
  calc
    _ ≤ ∑ e, 2*(n:ℝ)*(M e.castSucc+G e) := sum_le_sum fun e _ => hEdge e
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib]
      gcongr
theorem critical_scalar_transfer (n : ℕ+) (o : SpinLevel n → ℂ) :
    let p := spinProbability n 2
    let s (u : SpinLevel n) := (twiceSectorSpin n u:ℝ)/2
    let g (u : SpinLevel n) := s u * ‖o u‖
    (∑ u, p u * (g u)^2) ≤ spinChainVariance n 2 g +
      spinCasimirMoment n 2 * spinCoefficientMass n 2 o := by
  intro p s g
  have hcs : (∑ u, p u * g u)^2 ≤ (∑ u, p u * (s u)^2) * spinCoefficientMass n 2 o := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun u _ => mul_nonneg (spinProbability_pos ..).le (sq_nonneg _)
    · exact fun u _ => mul_nonneg (spinProbability_pos ..).le (sq_nonneg _)
    · intro u _
      change (p u * (s u * ‖o u‖))^2 ≤ (p u * (s u)^2) * (p u * ‖o u‖^2)
      exact (by ring : _ = _).le
  have hm : ∑ u, p u * (s u)^2 ≤ spinCasimirMoment n 2 := by
    apply sum_le_sum
    intro u hu
    apply mul_le_mul_of_nonneg_left _ (spinProbability_pos ..).le
    change (s u)^2 ≤ s u*(s u+1)
    have : 0 ≤ s u := by dsimp [s]; positivity
    linarith
  have ho : 0 ≤ spinCoefficientMass n 2 o := sum_nonneg fun u _ =>
    mul_nonneg (spinProbability_pos ..).le (sq_nonneg _)
  rw [variance_add_mean p g (spinProbability_sum ..)]
  exact add_le_add_right (hcs.trans (mul_le_mul_of_nonneg_right hm ho)) _
end PhaseDiagram
end
section
namespace PhaseDiagram
open Papers.arxiv_2607_21798 Matrix Finset
private theorem phase_CriticalProjected_projectedMagnetization_drop_zero (n : ℕ+) (o : SpinLevel n → ℂ) :
    projectedMagnetization n (fun u ↦ if twiceSectorSpin n u = 0 then 0 else o u) =
      projectedMagnetization n o := by
  let b (u : SpinLevel n) := if twiceSectorSpin n u = 0 then o u else 0
  have hz : projectedMagnetization n b = 0 := by
    apply (gibbsKMS_self_re_eq_zero_iff (hamiltonians_isHermitian n).2 0 _).mp
    rw [gibbsKMS_projectedMagnetization, Complex.ofReal_re]
    apply sum_eq_zero
    intro u _
    by_cases hu : twiceSectorSpin n u = 0 <;> simp [b, hu]
  calc
    _ = projectedMagnetization n o - projectedMagnetization n b := by
      simp only [projectedMagnetization, ← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      by_cases hu : twiceSectorSpin n u = 0 <;> simp [b, hu]
    _ = _ := by rw [hz, sub_zero]
theorem critical_projected :
    ∃ k > 0, ∀ (n : ℕ+), 2 ≤ (n:ℕ) → ∀ o : SpinLevel n → ℂ,
      let X := projectedMagnetization n o
      (k / Real.sqrt n) * (gibbsKMS (workingHamiltonian n) 2 X X).re ≤
      (gibbsKMS (workingHamiltonian n) 2 X (-(workingDavies n 2 X))).re := by
  obtain ⟨a,ha,hp⟩ := spinChain_poincare_lower (β:=2) (by norm_num)
  let K := 2/a + 2400
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨Real.exp (-2) / (144*K), by positivity, fun n hn o => ?_⟩
  let f (u : SpinLevel n) := if twiceSectorSpin n u = 0 then 0 else o u
  let g (u : SpinLevel n) := ((twiceSectorSpin n u:ℝ)/2) * ‖f u‖
  let A := spinCoefficientMass n 2 f + spinCoefficientFullGradient n 2 f
  let w := Real.sqrt n
  have hn0 : (0:ℝ)<n := by exact_mod_cast n.pos
  have hw : 0<w := Real.sqrt_pos.mpr hn0
  have hA : spinCoefficientMass n 2 f ≤ A := by
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro e _
    apply mul_nonneg _ (sq_nonneg _)
    apply mul_nonneg (spinProbability_pos ..).le
    have h := upper_edge_spin_ge_one n e
    nlinarith only [h, sq_nonneg ((twiceSectorSpin n e.castSucc : ℝ) / 2 - 1)]
  have hM : 0 ≤ spinCoefficientMass n 2 f := sum_nonneg fun u _ =>
    mul_nonneg (spinProbability_pos ..).le (sq_nonneg _)
  have hvar := hp n g
  simp only at hvar
  have he := spinChainEnergy_norm_le n 2 f
  change spinChainEnergy n 2 g ≤ 2*(n:ℝ)*A at he
  have hv : spinChainVariance n 2 g ≤ (2/a) * ((n:ℝ)*w) * A := by
    have hh := mul_le_mul_of_nonneg_right (hvar.trans he) hw.le
    change a*w⁻¹*spinChainVariance n 2 g*w ≤ _ at hh
    field_simp at hh ⊢
    linarith only [hh]
  have hpow : (n:ℝ)^(3/2:ℝ) = (n:ℝ)*w := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hn0,Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hmom := critical_moment_upper n
  rw [hpow] at hmom
  have hmean := mul_le_mul hmom hA hM (by positivity : 0 ≤ 2400*((n:ℝ)*w))
  have htrans := critical_scalar_transfer n f
  let X := projectedMagnetization n f
  have hnorm : (gibbsKMS (workingHamiltonian n) 2 X X).re ≤ ∑ u, spinProbability n 2 u*(g u)^2 := by
    rw [show X = _ from rfl, gibbsKMS_projectedMagnetization, Complex.ofReal_re]
    apply sum_le_sum
    intro u _
    dsimp [g]
    let t := twiceSectorSpin n u
    have hS : t = 0 ∨ 1 ≤ t := by omega
    rcases hS with h|h
    · change twiceSectorSpin n u = 0 at h
      simp [h]
    · have ht : (1:ℝ) ≤ (twiceSectorSpin n u:ℝ) := by exact_mod_cast h
      apply le_of_sub_nonneg
      have hprod := mul_nonneg (spinProbability_pos n 2 u).le
        (mul_nonneg (sq_nonneg ‖f u‖) (mul_nonneg (by linarith : 0 ≤ (twiceSectorSpin n u:ℝ))
          (by linarith : 0 ≤ (twiceSectorSpin n u:ℝ)-1)))
      nlinarith only [hprod]
  have hz : ∀ u, twiceSectorSpin n u = 0 → f u = 0 := fun u hu => by simp [f,hu]
  have henergy := projectedMagnetization_energy_lower n (β:=2) (by norm_num) f hz
  dsimp only at henergy htrans ⊢
  rw [← phase_CriticalProjected_projectedMagnetization_drop_zero n o]
  change _ * (gibbsKMS _ 2 X X).re ≤ _
  apply le_trans _ henergy
  have bound : (gibbsKMS (workingHamiltonian n) 2 X X).re ≤ K*((n:ℝ)*w)*A := by
    dsimp only [K]
    linarith only [hnorm,htrans,hmean,hv]
  change Real.exp (-2)/(144*K)/w * _ ≤ (n:ℝ)/144 * Real.exp (-2) * A
  field_simp
  linarith only [bound]
end PhaseDiagram
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
end DaviesPort.Spin
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
end DaviesPort
end
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
end DaviesMissionPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
private theorem variance_PhysicalMoment_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hzx hyz
end DaviesPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator
theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *
end DaviesPort
end
section
open Papers.arxiv_2607_21798
namespace DaviesPort
end DaviesPort
end
section
namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith
theorem sum_spins_eq {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℝ → M) :
    ∑ s ∈ spins n, f s = ∑ u : SpinLevel n, f (gridSpin n u) := by
  classical
  rw [spins, Finset.sum_image ?_]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [gridSpin_eq]
  · intro i _ j _ h
    exact_mod_cast (show (i : ℝ) = j by linarith)
end DaviesPort
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]
end HeisenbergPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]
end DaviesMissionPort
end
section
namespace DaviesPort.Radial
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable abbrev spinLevelProjector (n : ℕ+) (u : SpinLevel n) := Pi n (gridSpin n u)
theorem Hn_eigenspaceProj (n : ℕ+) (s : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) (energy n s) = Pi n s := by
  let r : ℝ := -((n : ℕ) : ℝ)⁻¹
  have hr : r ≠ 0 := by dsimp [r]; exact neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast n.ne_zero))
  have hH : Hn n = r • S2tot n := by
    change (-((n : ℕ) : ℂ)⁻¹) • S2tot n = r • S2tot n
    rw [← Complex.coe_smul]
    simp [r]
  have hE : energy n s = r * (s * (s + 1)) := by unfold energy r; ring
  rw [PaperLib.Matrix.eigenspaceProj_def, hH, hE, spinProj_eq_cfc,
    ← cfc_comp_const_mul r _ _ (((S2tot n).finite_real_spectrum.image _).continuousOn _)
      (S2tot_isHermitian n).isSelfAdjoint]
  apply cfc_congr
  intro t _
  simp [Set.indicator, mul_right_inj' hr]
end DaviesPort.Radial
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
theorem spinAt_eq_siteSpin {n : ℕ} (i : Fin n) (a : Fin 3) :
    DaviesMFHeis.spinAt i a = siteSpin a i := by
  rw [siteSpin, ← pauliAt_eq_sitePauli]
  ext x y
  simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, MFHeisGibbs.pauliAt, Matrix.of_apply,
    Matrix.smul_apply]
  split_ifs <;> simp
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
theorem Hn_eq_workingHamiltonian (n : ℕ+) :
    MFHeisGibbs.Hn n = workingHamiltonian n := by
  simp [MFHeisGibbs.Hn, workingHamiltonian_def, totalSpinSquared, Stot_eq_collectiveSpin, pow_two]
theorem daviesGen_eq_daviesLinearMap {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ) (β : ℝ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A = daviesLinearMap H hH A β := by
  apply LinearMap.ext
  intro X
  rw [daviesGen_action, bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, bohrComponent_subtype]
theorem Lloc_eq_workingDavies (β : ℝ) (n : ℕ+) :
    DaviesMFHeis.Lloc β n = workingDavies n β := by
  unfold DaviesMFHeis.Lloc
  rw [daviesGen_eq_daviesLinearMap]
  simp_rw [spinAt_eq_siteSpin]
  have congH {H K : MFHeisGibbs.Op n} (h : H = K) (hH : H.IsHermitian)
      (hK : K.IsHermitian) (J : Fin (n : ℕ) × Fin 3 → MFHeisGibbs.Op n) :
      daviesLinearMap H hH J β = daviesLinearMap K hK J β := by subst K; rfl
  rw [congH (Hn_eq_workingHamiltonian n) _ (hamiltonians_isHermitian n).2]
  apply LinearMap.ext
  intro X
  simp only [workingDavies, daviesLinearMap_apply, hamiltonianDavies, sectorDavies,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  rw [Finset.sum_comm]
end HeisenbergPort
end
section
namespace DaviesPort.Projected
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
open scoped Matrix.Norms.L2Operator
theorem projector_eq (n : ℕ+) (u : SpinLevel n) : Pi n (gridSpin n u) = spinLevelProjector n u := by
  rw [← Radial.Hn_eigenspaceProj, Hn_eq_workingHamiltonian]
  exact workingHamiltonian_eigenspaceProj_level n u
theorem magnetization_eq (n : ℕ+) (o : ℝ → ℂ) :
    Stot n 2 * ∑ s ∈ spins n, o s • Pi n s = projectedMagnetization n (fun u ↦ o (gridSpin n u)) := by
  rw [sum_spins_eq, Finset.mul_sum, projectedMagnetization]
  apply Finset.sum_congr rfl
  intro u _
  have h : Commute (Stot n 2) (Pi n (gridSpin n u)) := by
    rw [spinProj_eq_cfc]
    exact ((casimir_commutes n 2).cfc_real _).symm
  rw [Matrix.mul_smul, h.eq, projector_eq, Stot_eq_collectiveSpin]
end DaviesPort.Projected
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort DaviesPort DaviesMissionPort
theorem critical_projected_coordinates (n : ℕ+) (k : ℝ) :
    (∀ o : ℝ → ℂ, let X := Stot n 2 * ∑ s ∈ spins n, o s • Pi n s
      k * kmsNormSq 2 X ≤ dirichlet 2 (Lloc 2 n) X) ↔
    (∀ f : SpinLevel n → ℂ, let X := projectedMagnetization n f
      k * (gibbsKMS (workingHamiltonian n) 2 X X).re ≤
        (gibbsKMS (workingHamiltonian n) 2 X (-(workingDavies n 2 X))).re) := by
  classical
  simp only [Projected.magnetization_eq n, kmsNormSq,dirichlet,kmsInner_eq_gibbsKMS,
    Hn_eq_workingHamiltonian n,Lloc_eq_workingDavies 2 n]
  constructor
  · intro h f
    have hinj : Function.Injective (gridSpin n) := by
      intro u v he
      rw [gridSpin_eq,gridSpin_eq] at he
      exact Fin.ext (by exact_mod_cast (show (u.val : ℝ) = (v.val : ℝ) by linarith))
    simpa only [hinj.extend_apply] using h (Function.extend (gridSpin n) f (fun _ ↦ 0))
  · exact fun h o => h (fun u ↦ o (gridSpin n u))
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis
theorem critical_magnetization_coercivity :
    ∃ k > 0, ∀ n : ℕ, 2 ≤ n → ∀ o : ℝ → ℂ,
      let X := Stot n 2 * ∑ s ∈ spins n, o s • Pi n s
      (k / Real.sqrt n) * kmsNormSq 2 X ≤ dirichlet 2 (Lloc 2 n) X := by
  obtain ⟨k,hk,h⟩ := critical_projected
  refine ⟨k,hk,fun n hn => ?_⟩
  let N : ℕ+ := ⟨n,by omega⟩
  exact (critical_projected_coordinates N (k / Real.sqrt n)).mpr (h N hn)
end PhaseDiagram
end
open MFHeisGibbs DaviesMFHeis
theorem solution :
    ∃ k > 0, ∀ n : ℕ, 2 ≤ n → ∀ o : ℝ → ℂ,
      let X := Stot n 2 * ∑ s ∈ spins n, o s • Pi n s
      (k / Real.sqrt n) * kmsNormSq 2 X ≤ dirichlet 2 (Lloc 2 n) X :=
  PhaseDiagram.critical_magnetization_coercivity
