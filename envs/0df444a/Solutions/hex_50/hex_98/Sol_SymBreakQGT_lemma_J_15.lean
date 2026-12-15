-- Prove2me | solution 1 for SymBreakQGT.lemma_J_15
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:57:54.142614+00:00
-- url     : https://prove2.me/submissions/842d4859-303e-4ae1-b839-d44a346d8c1b

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT
namespace HJ
open OneHalfDeFinetti

variable {D : ℕ}

lemma rank_iff (μ : Fin D → ℝ) (hμ : Antitone μ) (i : Fin D) :
    (i : ℕ) < rankOf μ ↔ 0 < μ i := by
  classical
  unfold rankOf
  constructor
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun j => 0 < μ j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn (lt_of_lt_of_le hj (hμ (not_lt.mp hji)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun j => 0 < μ j) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h (hμ hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

lemma avg_bound (B : Finset (Fin D)) (hne : B.Nonempty) (f : Fin D → ℝ) (lo hi : ℝ)
    (h : ∀ a ∈ B, lo ≤ f a ∧ f a ≤ hi) :
    lo ≤ (∑ a ∈ B, f a) / (B.card : ℝ) ∧ (∑ a ∈ B, f a) / (B.card : ℝ) ≤ hi := by
  have hc : (0:ℝ) < B.card := by exact_mod_cast hne.card_pos
  constructor
  · rw [le_div_iff₀ hc]
    have := Finset.card_nsmul_le_sum B f lo (fun a ha => (h a ha).1)
    rw [nsmul_eq_mul] at this; linarith
  · rw [div_le_iff₀ hc]
    have := Finset.sum_le_card_nsmul B f hi (fun a ha => (h a ha).2)
    rw [nsmul_eq_mul] at this; linarith


lemma sum_dite_sub {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P] [Fintype {a // P a}]
    (F : {a // P a} → ℝ) :
    ∑ a, (if h : P a then F ⟨a, h⟩ else 0) = ∑ j : {a // P a}, F j := by
  classical
  symm
  calc ∑ j : {a // P a}, F j
      = ∑ j : {a // P a}, (fun a => if h : P a then F ⟨a, h⟩ else 0) j.1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [dif_pos j.2]
    _ = ∑ a ∈ Finset.univ.image (Subtype.val : {a // P a} → β),
          (if h : P a then F ⟨a, h⟩ else 0) := by
        rw [Finset.sum_image]
        intro a _ b _ h; exact Subtype.ext h
    _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        have : ¬ P a := by
          intro h; apply ha
          exact Finset.mem_image.mpr ⟨⟨a, h⟩, Finset.mem_univ _, rfl⟩
        rw [dif_neg this]

abbrev JS (μ : Fin D → ℝ) : Type := {kl : Fin D × Fin D // μ kl.2 < μ kl.1}

lemma sum_J_le (μ : Fin D → ℝ) [Fintype (JS μ)] (f : Fin D × Fin D → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ j : JS μ, f j.1 ≤ ∑ p, f p := by
  classical
  rw [← sum_dite_sub (fun kl : Fin D × Fin D => μ kl.2 < μ kl.1) (fun j : JS μ => f j.1)]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact le_refl _
  · exact hf p

lemma U_entry (μ : Fin D → ℝ) [Fintype (JS μ)] (coef : JS μ → ℂ) (a b : Fin D) :
    (∑ j : JS μ, coef j • Matrix.single j.1.1 j.1.2 (1:ℂ)) a b =
      if h : μ b < μ a then coef ⟨(a, b), h⟩ else 0 := by
  classical
  rw [Matrix.sum_apply]
  by_cases h : μ b < μ a
  · rw [dif_pos h, Finset.sum_eq_single (⟨(a, b), h⟩ : JS μ)]
    · simp [Matrix.single_apply]
    · intro j _ hj
      have : ¬ (j.1.1 = a ∧ j.1.2 = b) := by
        intro hh; apply hj
        exact Subtype.ext (Prod.ext hh.1 hh.2)
      simp [Matrix.single_apply, this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have : ¬ (j.1.1 = a ∧ j.1.2 = b) := by
      intro hh; apply h
      rw [← hh.1, ← hh.2]; exact j.2
    simp [Matrix.single_apply, this]

lemma hs_U (μ : Fin D → ℝ) [Fintype (JS μ)] (coef : JS μ → ℂ) :
    ∑ a, ∑ b, ‖(∑ j : JS μ, coef j • Matrix.single j.1.1 j.1.2 (1:ℂ)) a b‖ ^ 2 =
      ∑ j : JS μ, ‖coef j‖ ^ 2 := by
  classical
  rw [← sum_dite_sub (fun kl : Fin D × Fin D => μ kl.2 < μ kl.1) (fun j : JS μ => ‖coef j‖ ^ 2),
    ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [U_entry]
  split_ifs with hp
  · rfl
  · simp

lemma hs_L (μ : Fin D → ℝ) [Fintype (JS μ)] (coef : JS μ → ℂ) :
    ∑ a, ∑ b, ‖(∑ j : JS μ, coef j • Matrix.single j.1.2 j.1.1 (1:ℂ)) a b‖ ^ 2 =
      ∑ j : JS μ, ‖coef j‖ ^ 2 := by
  classical
  rw [← hs_U μ coef, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sum_apply, Matrix.sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.single_apply, and_comm]

lemma swap_sum (f : Fin D → Fin D → ℝ) : ∑ p : Fin D × Fin D, f p.2 p.1 = ∑ i, ∑ j, f i j := by
  rw [Fintype.sum_prod_type (fun p : Fin D × Fin D => f p.2 p.1), Finset.sum_comm]

lemma prod_sum (f : Fin D → Fin D → ℝ) : ∑ p : Fin D × Fin D, f p.1 p.2 = ∑ i, ∑ j, f i j := by
  rw [Fintype.sum_prod_type (fun p : Fin D × Fin D => f p.1 p.2)]

lemma dstar_nonneg (μ : Fin D → ℝ) : 0 ≤ deltaStar μ := by
  classical
  unfold deltaStar
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    linarith
  · exact le_refl _

lemma dstar (μ : Fin D → ℝ) (j : JMode μ) :
    0 < deltaStar μ ∧ deltaStar μ ≤ μ j.1.1 - μ j.1.2 := by
  classical
  unfold deltaStar
  have hne : ((Finset.univ : Finset (Fin D × Fin D)).filter fun kl => μ kl.2 < μ kl.1).Nonempty :=
    ⟨j.1, by simp [j.2]⟩
  rw [dif_pos hne]
  constructor
  · rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    linarith
  · exact Finset.inf'_le _ (by simp [j.2])

lemma avg_typ (μ : Fin D → ℝ) (hμ : Antitone μ) (α : ℝ) {n : ℕ} (lam : Fin D → ℕ)
    (hlam : lam ∈ typicalSet μ α n) (i : Fin D) (hi : 0 < μ i) :
    n * μ i - (n : ℝ) ^ α ≤ blockAvg μ lam i ∧ blockAvg μ lam i ≤ n * μ i + (n : ℝ) ^ α := by
  obtain ⟨_, hrow, htyp⟩ := hlam
  have hb : ∀ a, μ a = μ i → |(lam a : ℝ) - n * μ i| ≤ (n : ℝ) ^ α := by
    intro a ha
    have := htyp a ((rank_iff μ hμ a).mpr (ha ▸ hi))
    rwa [ha] at this
  unfold blockAvg
  rw [if_pos hi]
  apply avg_bound
  · exact ⟨i, by simp⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have := abs_le.mp (hb a ha)
    constructor <;> linarith

lemma avg_range (μ : Fin D → ℝ) {n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ Par n D) (i : Fin D) :
    0 ≤ blockAvg μ lam i ∧ blockAvg μ lam i ≤ n := by
  have h' : lam ∈ (Fintype.piFinset fun _ : Fin D => Finset.range (n + 1)).filter
      (fun la => (∀ i j : Fin D, i ≤ j → la j ≤ la i) ∧ ∑ i, la i = n) := hlam
  have h1 := (Finset.mem_filter.mp h').1
  rw [Fintype.mem_piFinset] at h1
  unfold blockAvg
  by_cases hi : 0 < μ i
  · rw [if_pos hi]
    apply avg_bound
    · exact ⟨i, by simp⟩
    · intro a _
      have := Finset.mem_range.mp (h1 a)
      constructor
      · positivity
      · exact_mod_cast Nat.lt_succ_iff.mp this
  · rw [if_neg hi]
    exact ⟨le_refl _, Nat.cast_nonneg n⟩

lemma gap_bounds (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (α : ℝ)
    (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n, ∀ j : JMode μ,
      0 < deltaStar μ * n ∧ deltaStar μ * n / 2 ≤ blockGap μ lam j.1.1 j.1.2 ∧
        blockGap μ lam j.1.1 j.1.2 ≤ 2 * n := by
  by_cases hJ : Nonempty (JMode μ)
  swap
  · exact Filter.Eventually.of_forall (fun n lam _ j => absurd ⟨j⟩ hJ)
  obtain ⟨j0⟩ := hJ
  have hd := (dstar μ j0).1
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 - α))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith [hα.2])
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr (fun n => ?_)
    simp only [Function.comp]
    congr 1; ring
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (α - 1) ≤ deltaStar μ / 4 :=
    ht.eventually_le_const (by positivity)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn1 hn2 lam hlam j
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn2
  have hnα : (n : ℝ) ^ α = (n : ℝ) ^ (α - 1) * n := by
    rw [← Real.rpow_add_one hnpos.ne']; congr 1; ring
  have hnα' : (n : ℝ) ^ α ≤ deltaStar μ / 4 * n := by
    rw [hnα]; exact mul_le_mul_of_nonneg_right hn1 hnpos.le
  have hjk : 0 < μ j.1.1 := lt_of_le_of_lt (hμ0 _) j.2
  have hk := avg_typ μ hμ α lam hlam j.1.1 hjk
  have hl : blockAvg μ lam j.1.2 ≤ n * μ j.1.2 + (n : ℝ) ^ α := by
    by_cases hl0 : 0 < μ j.1.2
    · exact (avg_typ μ hμ α lam hlam j.1.2 hl0).2
    · unfold blockAvg; rw [if_neg hl0]
      have := hμ0 j.1.2
      have h3 : (0:ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg hnpos.le α
      positivity
  have hdj := (dstar μ j).2
  have hr1 := avg_range μ lam hlam.1 j.1.1
  have hr2 := avg_range μ lam hlam.1 j.1.2
  refine ⟨by positivity, ?_, ?_⟩
  · unfold blockGap
    have : (n : ℝ) * deltaStar μ ≤ n * (μ j.1.1 - μ j.1.2) :=
      mul_le_mul_of_nonneg_left hdj hnpos.le
    nlinarith
  · unfold blockGap; linarith [hr1.2, hr2.1]

lemma norm_coef (z : ℂ) (s : ℝ) (hs : 0 < s) :
    ‖z * ((Real.sqrt s)⁻¹ : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / s := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s),
    mul_pow, inv_pow, Real.sq_sqrt hs.le, div_eq_mul_inv]

lemma norm_coef' (z : ℂ) (s : ℝ) (hs : 0 < s) :
    ‖(Real.sqrt s : ℂ) * z‖ ^ 2 = s * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s),
    mul_pow, Real.sq_sqrt hs.le]

end HJ
end SymBreakQGT

open SymBreakQGT SymBreakQGT.HJ OneHalfDeFinetti

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n,
      (∀ x : JMode μ → ℂ, hsNorm (Lmat μ lam x) ≤ Real.sqrt (2 / (deltaStar μ * n)) * khorNorm x) ∧
      (∀ u : JMode μ → ℂ, hsNorm (Umat μ lam (fun j => star (u j))) ≤
        Real.sqrt (2 / (deltaStar μ * n)) * khorNorm u) ∧
      (∀ X ∈ nMinus μ, khorNorm (LmatInv μ lam X) ≤ Real.sqrt (2 * n) * hsNorm X) ∧
      (∀ Y ∈ nPlus μ, khorNorm (UmatInv μ lam Y) ≤ Real.sqrt (2 * n) * hsNorm Y) := by
  filter_upwards [gap_bounds μ hμ hμ0 α hα] with n hn lam hlam
  have hgap := hn lam hlam
  have hspos : ∀ j : JMode μ, 0 < blockGap μ lam j.1.1 j.1.2 := fun j => by
    have := hgap j; linarith [this.1, this.2.1]
  have key1 : ∀ z : JMode μ → ℂ,
      ∑ j : JMode μ, ‖z j * ((Real.sqrt (blockGap μ lam j.1.1 j.1.2))⁻¹ : ℂ)‖ ^ 2 ≤
        2 / (deltaStar μ * n) * ∑ j, ‖z j‖ ^ 2 := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_coef _ _ (hspos j)]
    obtain ⟨h1, h2, _⟩ := hgap j
    rw [div_le_iff₀ (hspos j)]
    have hne := h1.ne'
    have h3 : 2 / (deltaStar μ * n) * (deltaStar μ * n / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 (deltaStar μ * (n:ℝ))]
      exact div_self (mul_ne_zero hne two_ne_zero)
    have h4 : (0:ℝ) ≤ ‖z j‖ ^ 2 := by positivity
    have h5 : (0:ℝ) ≤ 2 / (deltaStar μ * n) := by positivity
    calc ‖z j‖ ^ 2 = 2 / (deltaStar μ * n) * (deltaStar μ * n / 2) * ‖z j‖ ^ 2 := by rw [h3, one_mul]
      _ ≤ 2 / (deltaStar μ * n) * blockGap μ lam j.1.1 j.1.2 * ‖z j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h5) h4
      _ = _ := by ring
  have key2 : ∀ g : JMode μ → ℂ,
      ∑ j : JMode μ, ‖(Real.sqrt (blockGap μ lam j.1.1 j.1.2) : ℂ) * g j‖ ^ 2 ≤
        2 * n * ∑ j, ‖g j‖ ^ 2 := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_coef' _ _ (hspos j)]
    exact mul_le_mul_of_nonneg_right (hgap j).2.2 (by positivity)
  have hc0 : (0:ℝ) ≤ 2 / (deltaStar μ * n) :=
    div_nonneg (by norm_num) (mul_nonneg (dstar_nonneg μ) (Nat.cast_nonneg n))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold hsNorm khorNorm Lmat
    rw [← Real.sqrt_mul hc0]
    apply Real.sqrt_le_sqrt
    refine le_trans (le_of_eq ?_) (key1 x)
    exact @hs_L D μ (show Fintype (JMode μ) from inferInstance) _
  · intro u
    unfold hsNorm khorNorm Umat
    rw [← Real.sqrt_mul hc0]
    apply Real.sqrt_le_sqrt
    have h1 := key1 (fun j => star (u j))
    simp only [norm_star] at h1
    refine le_trans (le_of_eq ?_) h1
    exact @hs_U D μ (show Fintype (JMode μ) from inferInstance) _
  · intro X _
    unfold hsNorm khorNorm LmatInv
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    refine (key2 (fun j => X j.1.2 j.1.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := @sum_J_le D μ (show Fintype (JMode μ) from inferInstance) (fun p => ‖X p.2 p.1‖ ^ 2)
      (fun p => by positivity)
    refine this.trans (le_of_eq ?_)
    exact swap_sum (fun a b => ‖X a b‖ ^ 2)
  · intro Y _
    unfold hsNorm khorNorm UmatInv
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    refine (key2 (fun j => Y j.1.1 j.1.2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := @sum_J_le D μ (show Fintype (JMode μ) from inferInstance) (fun p => ‖Y p.1 p.2‖ ^ 2)
      (fun p => by positivity)
    refine this.trans (le_of_eq ?_)
    exact prod_sum (fun a b => ‖Y a b‖ ^ 2)
