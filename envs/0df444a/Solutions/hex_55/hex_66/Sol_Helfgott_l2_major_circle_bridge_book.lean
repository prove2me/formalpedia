-- Prove2me | solution 1 for Helfgott.l2_major_circle_bridge_book
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T02:12:51.002616+00:00
-- url     : https://prove2.me/submissions/0163a239-a27e-4862-b1d3-e176bbf5c4f2

import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

private instance fact_zero_lt_one_bridge : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma majorKernel_eq_hBase (u : ℝ) :
    majorKernel u = TernaryGoldbach.Helfgott.hBase u := by
  unfold majorKernel TernaryGoldbach.Helfgott.hBase
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 2 <;> simp [hu]

private lemma bandKernel_eq_F_of_ne_one {H w : ℝ} (hH : H ≠ 0) (hw0 : 0 < w) (hw1 : w ≠ 1) :
    bandKernel H w = TernaryGoldbach.Helfgott.F H w := by
  have hlog : Real.log w ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hw0 hw1
  unfold bandKernel TernaryGoldbach.Helfgott.F
  rw [Real.sinc_of_ne_zero (mul_ne_zero hH hlog)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hH, hlog, hpi]

private lemma ae_ne_one_Ioi : ∀ᵐ w ∂(volume.restrict (Set.Ioi (0 : ℝ))), w ≠ (1 : ℝ) := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  have hset : {w : ℝ | ¬w ≠ 1} = {(1 : ℝ)} := by
    ext w
    simp
  rw [hset]
  exact measure_singleton (1 : ℝ)

private lemma bandLimitedMajorKernel_200_eq_hH (t : ℝ) :
    bandLimitedMajorKernel 200 t = TernaryGoldbach.Helfgott.hH 200 t := by
  unfold bandLimitedMajorKernel mellinConv TernaryGoldbach.Helfgott.hH
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ne_one_Ioi] with w hw0 hw1
  rw [majorKernel_eq_hBase (t / w), bandKernel_eq_F_of_ne_one (by norm_num) hw0 hw1]

private lemma etaPlus_eq_book (t : ℝ) :
    etaPlus t = TernaryGoldbach.Helfgott.etaPlus t := by
  unfold etaPlus TernaryGoldbach.Helfgott.etaPlus
  rw [bandLimitedMajorKernel_200_eq_hH t]

private lemma fourier_coe_nat_eq_e (n : ℕ) (α : ℝ) :
    fourier (n : ℤ) (α : AddCircle (1 : ℝ)) = TernaryGoldbach.e ((n : ℝ) * α) := by
  rw [fourier_coe_apply]
  unfold TernaryGoldbach.e
  congr 1
  push_cast
  ring

private lemma coordinatedExpSum_etaPlus_coe (x α : ℝ) :
    coordinatedExpSum etaPlus x (α : AddCircle (1 : ℝ)) =
      TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α := by
  unfold coordinatedExpSum expSum TernaryGoldbach.Helfgott.S
  refine tsum_congr fun n => ?_
  dsimp only
  rw [etaPlus_eq_book ((n : ℝ) / x), fourier_coe_nat_eq_e n α]

private lemma dist_coe_coe_eq_abs_sub_round (t c : ℝ) :
    dist (t : AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)) =
      |(t - c) - (round (t - c) : ℝ)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have hz : (((round (t - c) : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨round (t - c), by simp [zsmul_eq_mul]⟩
  have hshift : (((t - c - (round (t - c) : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      (((t - c) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, hz, sub_zero]
  rw [← hshift]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2
    (by simpa using abs_sub_round (t - c))

private lemma abs_sub_round_le_abs_sub_int (s : ℝ) (k : ℤ) :
    |s - (round s : ℝ)| ≤ |s - (k : ℝ)| := by
  have hr : |s - (round s : ℝ)| ≤ 1 / 2 := abs_sub_round s
  by_cases hk : k = round s
  · subst hk
    exact le_rfl
  · have hdiff_int : (1 : ℤ) ≤ |round s - k| := by
      have hne : round s - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have hpos : (0 : ℤ) < |round s - k| := abs_pos.mpr hne
      omega
    have hdiff_real : (1 : ℝ) ≤ |(round s : ℝ) - (k : ℝ)| := by
      have hcast : ((|round s - k| : ℤ) : ℝ) = |(round s : ℝ) - (k : ℝ)| := by
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hdiff_int
    have htri : |(round s : ℝ) - (k : ℝ)| ≤ |s - (round s : ℝ)| + |s - (k : ℝ)| := by
      calc |(round s : ℝ) - (k : ℝ)|
          = |((round s : ℝ) - s) + (s - (k : ℝ))| := by ring_nf
        _ ≤ |(round s : ℝ) - s| + |s - (k : ℝ)| := abs_add_le _ _
        _ = |s - (round s : ℝ)| + |s - (k : ℝ)| := by rw [abs_sub_comm]
    linarith

private lemma dist_coe_lt_iff_exists_int_Ioo (t c R : ℝ) :
    dist (t : AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)) < R ↔
      ∃ k : ℤ, t ∈ Set.Ioo (c + (k : ℝ) - R) (c + (k : ℝ) + R) := by
  rw [dist_coe_coe_eq_abs_sub_round]
  constructor
  · intro h
    refine ⟨round (t - c), ?_⟩
    rw [abs_lt] at h
    constructor <;> linarith
  · rintro ⟨k, hk1, hk2⟩
    have hlt : |(t - c) - (k : ℝ)| < R := by
      rw [abs_lt]
      constructor <;> linarith
    exact lt_of_le_of_lt (abs_sub_round_le_abs_sub_int (t - c) k) hlt

private lemma preimage_majorArcs_eq (δ : ℝ) (r : ℕ) (x : ℝ) :
    ((fun t : ℝ => (t : AddCircle (1 : ℝ))) ⁻¹' majorArcs δ r x) =
      TernaryGoldbach.Helfgott.majorArcs δ (r : ℝ) x := by
  ext t
  simp only [Set.mem_preimage, majorArcs, TernaryGoldbach.Helfgott.majorArcs,
    Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨q, a₀, hq0, ha₀q, hcop, hcase⟩
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq0)
    have hcopZ : IsCoprime (a₀ : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rcases hcase with ⟨hodd, hqr, hdist⟩ | ⟨heven, hqr, hdist⟩
    · obtain ⟨k, hk⟩ := (dist_coe_lt_iff_exists_int_Ioo t ((a₀ : ℝ) / (q : ℝ))
        (δ * (r : ℝ) / (2 * (q : ℝ) * x))).mp hdist
      left
      refine ⟨q, ⟨hq0, Nat.cast_le.mpr hqr, hodd⟩, (a₀ : ℤ) + (q : ℤ) * k, ?_, ?_⟩
      · exact hcopZ.add_mul_left_left k
      · have hdiv : (((a₀ : ℤ) + (q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q : ℝ) + (k : ℝ) := by
          push_cast
          field_simp [hq_ne]
        rw [Set.mem_Ioo] at hk ⊢
        rw [hdiv]
        exact hk
    · obtain ⟨k, hk⟩ := (dist_coe_lt_iff_exists_int_Ioo t ((a₀ : ℝ) / (q : ℝ))
        (δ * (r : ℝ) / ((q : ℝ) * x))).mp hdist
      right
      have hqr' : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hqr
      refine ⟨q, ⟨hq0, hqr', heven⟩, (a₀ : ℤ) + (q : ℤ) * k, ?_, ?_⟩
      · exact hcopZ.add_mul_left_left k
      · have hdiv : (((a₀ : ℤ) + (q : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q : ℝ) + (k : ℝ) := by
          push_cast
          field_simp [hq_ne]
        rw [Set.mem_Ioo] at hk ⊢
        rw [hdiv]
        exact hk
  · rintro (⟨q, ⟨hq1, hqr, hodd⟩, a, hcop, ht⟩ | ⟨q, ⟨hq1, hqr, heven⟩, a, hcop, ht⟩)
    · have hq0 : 0 < q := hq1
      have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
      have hqZ_ne : (q : ℤ) ≠ 0 := ne_of_gt hqZ_pos
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq0)
      set rZ : ℤ := a % (q : ℤ)
      set k : ℤ := a / (q : ℤ)
      have hr0 : 0 ≤ rZ := Int.emod_nonneg a hqZ_ne
      have hrlt : rZ < (q : ℤ) := Int.emod_lt_of_pos a hqZ_pos
      set a₀ : ℕ := rZ.toNat
      have ha₀Z : (a₀ : ℤ) = rZ := Int.toNat_of_nonneg hr0
      have ha₀q : a₀ < q := by
        have : (a₀ : ℤ) < (q : ℤ) := by rw [ha₀Z]; exact hrlt
        exact_mod_cast this
      have ha_decomp : a = (a₀ : ℤ) + (q : ℤ) * k := by
        rw [ha₀Z]
        exact (Int.emod_add_mul_ediv a (q : ℤ)).symm
      have hcop₀ : Nat.Coprime a₀ q := by
        apply Nat.isCoprime_iff_coprime.mp
        have hcop' : IsCoprime ((a₀ : ℤ) + (q : ℤ) * k) (q : ℤ) := ha_decomp ▸ hcop
        exact IsCoprime.add_mul_left_left_iff.mp hcop'
      have hqr_nat : q ≤ r := by exact_mod_cast hqr
      refine ⟨q, a₀, hq0, ha₀q, hcop₀, Or.inl ⟨hodd, hqr_nat, ?_⟩⟩
      rw [dist_coe_lt_iff_exists_int_Ioo]
      refine ⟨k, ?_⟩
      have hdiv : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q : ℝ) + (k : ℝ) := by
        rw [ha_decomp]
        push_cast
        field_simp [hq_ne]
      rw [Set.mem_Ioo] at ht ⊢
      rw [← hdiv]
      exact ht
    · have hq0 : 0 < q := hq1
      have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
      have hqZ_ne : (q : ℤ) ≠ 0 := ne_of_gt hqZ_pos
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq0)
      set rZ : ℤ := a % (q : ℤ)
      set k : ℤ := a / (q : ℤ)
      have hr0 : 0 ≤ rZ := Int.emod_nonneg a hqZ_ne
      have hrlt : rZ < (q : ℤ) := Int.emod_lt_of_pos a hqZ_pos
      set a₀ : ℕ := rZ.toNat
      have ha₀Z : (a₀ : ℤ) = rZ := Int.toNat_of_nonneg hr0
      have ha₀q : a₀ < q := by
        have : (a₀ : ℤ) < (q : ℤ) := by rw [ha₀Z]; exact hrlt
        exact_mod_cast this
      have ha_decomp : a = (a₀ : ℤ) + (q : ℤ) * k := by
        rw [ha₀Z]
        exact (Int.emod_add_mul_ediv a (q : ℤ)).symm
      have hcop₀ : Nat.Coprime a₀ q := by
        apply Nat.isCoprime_iff_coprime.mp
        have hcop' : IsCoprime ((a₀ : ℤ) + (q : ℤ) * k) (q : ℤ) := ha_decomp ▸ hcop
        exact IsCoprime.add_mul_left_left_iff.mp hcop'
      have hqr_nat : q ≤ 2 * r := by
        have : (q : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by push_cast; exact hqr
        exact_mod_cast this
      refine ⟨q, a₀, hq0, ha₀q, hcop₀, Or.inr ⟨heven, hqr_nat, ?_⟩⟩
      rw [dist_coe_lt_iff_exists_int_Ioo]
      refine ⟨k, ?_⟩
      have hdiv : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q : ℝ) + (k : ℝ) := by
        rw [ha_decomp]
        push_cast
        field_simp [hq_ne]
      rw [Set.mem_Ioo] at ht ⊢
      rw [← hdiv]
      exact ht

private lemma isOpen_majorArcs_circle (δ : ℝ) (r : ℕ) (x : ℝ) :
    IsOpen (majorArcs δ r x) := by
  have heq : majorArcs δ r x =
      ⋃ q : ℕ, ⋃ a : ℕ, ⋃ (_ : 0 < q ∧ a < q ∧ Nat.Coprime a q),
        ((⋃ (_ : Odd q ∧ q ≤ r),
            Metric.ball (((a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) (δ * (r : ℝ) / (2 * (q : ℝ) * x))) ∪
         (⋃ (_ : Even q ∧ q ≤ 2 * r),
            Metric.ball (((a : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) (δ * (r : ℝ) / ((q : ℝ) * x)))) := by
    ext α
    simp only [majorArcs, Set.mem_iUnion, Set.mem_union, Metric.mem_ball]
    constructor
    · rintro ⟨q, a, hq, haq, hcop, (⟨ho, hqr, hd⟩ | ⟨he, hqr, hd⟩)⟩
      · exact ⟨q, a, ⟨hq, haq, hcop⟩, Or.inl ⟨⟨ho, hqr⟩, hd⟩⟩
      · exact ⟨q, a, ⟨hq, haq, hcop⟩, Or.inr ⟨⟨he, hqr⟩, hd⟩⟩
    · rintro ⟨q, a, ⟨hq, haq, hcop⟩, (⟨⟨ho, hqr⟩, hd⟩ | ⟨⟨he, hqr⟩, hd⟩)⟩
      · exact ⟨q, a, hq, haq, hcop, Or.inl ⟨ho, hqr, hd⟩⟩
      · exact ⟨q, a, hq, haq, hcop, Or.inr ⟨he, hqr, hd⟩⟩
  rw [heq]
  refine isOpen_iUnion fun q => isOpen_iUnion fun a => isOpen_iUnion fun _ => IsOpen.union ?_ ?_
  · exact isOpen_iUnion fun _ => Metric.isOpen_ball
  · exact isOpen_iUnion fun _ => Metric.isOpen_ball

private lemma volume_addCircle_one_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

theorem l2_major_circle_bridge_book_proof (x : ℝ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x,
      ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2) =
    (∫ α in majorArcs 8 150000 x,
      ‖coordinatedExpSum etaPlus x α‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  set F : AddCircle (1 : ℝ) → ℝ := fun α => ‖coordinatedExpSum etaPlus x α‖ ^ 2
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle :=
    volume_addCircle_one_eq_haar
  rw [← hvol]
  have hmeasC : MeasurableSet (majorArcs 8 150000 x) :=
    (isOpen_majorArcs_circle 8 150000 x).measurableSet
  rw [← MeasureTheory.integral_indicator hmeasC]
  have hpre := AddCircle.integral_preimage (1 : ℝ) (0 : ℝ)
    ((majorArcs 8 150000 x).indicator F)
  rw [zero_add] at hpre
  rw [← hpre]
  have hind : (fun a : ℝ => (majorArcs 8 150000 x).indicator F (a : AddCircle (1 : ℝ))) =
      (TernaryGoldbach.Helfgott.majorArcs 8 150000 x).indicator
        (fun a : ℝ => ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x a‖ ^ 2) := by
    funext a
    have hmem : ((a : AddCircle (1 : ℝ)) ∈ majorArcs 8 150000 x) ↔
        a ∈ TernaryGoldbach.Helfgott.majorArcs 8 150000 x := by
      have := Set.ext_iff.mp (preimage_majorArcs_eq 8 150000 x) a
      simpa using this
    by_cases ha : a ∈ TernaryGoldbach.Helfgott.majorArcs 8 150000 x
    · have haC : (a : AddCircle (1 : ℝ)) ∈ majorArcs 8 150000 x := hmem.mpr ha
      simp only [Set.indicator_of_mem haC, Set.indicator_of_mem ha, F,
        coordinatedExpSum_etaPlus_coe]
    · have haC : (a : AddCircle (1 : ℝ)) ∉ majorArcs 8 150000 x := fun h => ha (hmem.mp h)
      simp only [Set.indicator_of_notMem haC, Set.indicator_of_notMem ha]
  rw [hind]
  have hmeasR : MeasurableSet (TernaryGoldbach.Helfgott.majorArcs 8 150000 x) :=
    TernaryGoldbach.Helfgott.measurableSet_majorArcs 8 150000 x
  rw [MeasureTheory.setIntegral_indicator hmeasR, Set.inter_comm]

end Helfgott

open Helfgott

theorem solution (x : ℝ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x,
      ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2) =
    (∫ α in majorArcs 8 150000 x,
      ‖coordinatedExpSum etaPlus x α‖ ^ 2 ∂AddCircle.haarAddCircle) :=
  Helfgott.l2_major_circle_bridge_book_proof x
