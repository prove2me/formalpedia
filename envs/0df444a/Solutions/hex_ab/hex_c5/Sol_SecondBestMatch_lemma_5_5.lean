-- Prove2me | solution 1 for SecondBestMatch.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:08.032387+00:00
-- url     : https://prove2.me/submissions/d347b09a-758f-42bc-a6ab-f72c9867d882

import Mathlib
import Definitions.hex_64.hex_1e.Def_SecondBestMatch_LibFB
import Definitions.hex_e0.hex_75.Def_SecondBestMatch_IsCardTieOrder
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Definitions.hex_e7.hex_9c.Def_SecondBestMatch_gCoeff
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Theorems.hex_92.hex_06.Thm_SecondBestMatch_lemma_4_8
import Theorems.hex_0c.hex_d8.Thm_SecondBestMatch_lemma_4_9
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable
import Definitions.hex_93.hex_21.Def_SecondBestMatch_betaFn
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.L55Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

/-! ### The first-best allocation -/

noncomputable def fbAlloc (m : Market B S) (rank : Finset (B × S) → ℕ) :
    Profile B S → Finset (B × S) → ℝ :=
  fun t M => if M = firstBest m rank t then 1 else 0

theorem fb_mem (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) : firstBest m rank t ∈ m.family :=
  (Comb.tbm_spec m rank hm hrank _).1

theorem edgeProb_fb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (e : B × S) :
    edgeProb m (fbAlloc m rank) t e = if e ∈ firstBest m rank t then 1 else 0 := by
  unfold edgeProb fbAlloc
  rw [Finset.sum_ite_eq']
  have hmem := fb_mem m hm rank hrank t
  by_cases he : e ∈ firstBest m rank t <;> simp [Finset.mem_filter, hmem, he]

theorem gft_fb_eq_iSup (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) :
    gft (firstBest m rank t) t = ⨆ M : m.family, gft (M : Finset (B × S)) t := by
  have hmem := fb_mem m hm rank hrank t
  have : Nonempty m.family := ⟨⟨_, hmem⟩⟩
  refine le_antisymm ?_ ?_
  · exact le_ciSup (f := fun M : m.family => gft (M : Finset (B × S)) t)
      (Set.finite_range _).bddAbove ⟨_, hmem⟩
  · exact ciSup_le fun M => Comb.gft_le_firstBest m rank hm hrank t M.2

theorem iSup_nonneg (m : Market B S) (hm : m.IsValid) (t : Profile B S) :
    0 ≤ ⨆ M : m.family, gft (M : Finset (B × S)) t := by
  have h0 := Comb.AuxC.empty_mem m hm
  have := le_ciSup (f := fun M : m.family => gft (M : Finset (B × S)) t)
      (Set.finite_range _).bddAbove ⟨∅, h0⟩
  simpa [gft] using this

theorem firstBestGFT_nonneg (m : Market B S) (hm : m.IsValid) : 0 ≤ firstBestGFT m :=
  integral_nonneg fun t => iSup_nonneg m hm t

theorem ordGFT_fb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) : ordGFT m (fbAlloc m rank) = firstBestGFT m := by
  unfold ordGFT firstBestGFT
  congr 1
  funext t
  rw [← gft_fb_eq_iSup m hm rank hrank t]
  simp_rw [edgeProb_fb m hm rank hrank, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Comb.family_subset_edges m hm (fb_mem m hm rank hrank t))]
  rfl

theorem fb_buyer_mono (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (i : B) (v v' : ℝ) (h : v ≤ v') :
    buyerService m (fbAlloc m rank) (updateBuyer t i v) i ≤
      buyerService m (fbAlloc m rank) (updateBuyer t i v') i := by
  by_cases hmat : buyerMatched (firstBest m rank (updateBuyer t i v)) i
  · have := Comb.firstBest_buyer_mono m rank hm hrank (updateBuyer t i v) i v' hmat
      (by simp [updateBuyer]; exact h)
    rw [Meas.AuxM.updateBuyer_idem] at this
    unfold buyerService
    simp_rw [edgeProb_fb m hm rank hrank, this]
    exact le_rfl
  · have h0 : buyerService m (fbAlloc m rank) (updateBuyer t i v) i = 0 := by
      unfold buyerService
      apply Finset.sum_eq_zero
      intro e he
      rw [edgeProb_fb m hm rank hrank, if_neg]
      intro hin
      exact hmat ⟨e, hin, (Finset.mem_filter.1 he).2⟩
    rw [h0]
    unfold buyerService
    apply Finset.sum_nonneg
    intro e _
    rw [edgeProb_fb m hm rank hrank]
    split_ifs <;> norm_num

theorem fb_seller_anti (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (j : S) (c c' : ℝ) (h : c ≤ c') :
    sellerService m (fbAlloc m rank) (updateSeller t j c') j ≤
      sellerService m (fbAlloc m rank) (updateSeller t j c) j := by
  by_cases hmat : sellerMatched (firstBest m rank (updateSeller t j c')) j
  · have := Comb.firstBest_seller_mono m rank hm hrank (updateSeller t j c') j c hmat
      (by simp [updateSeller]; exact h)
    rw [Meas.AuxM.updateSeller_idem] at this
    unfold sellerService
    simp_rw [edgeProb_fb m hm rank hrank, this]
    exact le_rfl
  · have h0 : sellerService m (fbAlloc m rank) (updateSeller t j c') j = 0 := by
      unfold sellerService
      apply Finset.sum_eq_zero
      intro e he
      rw [edgeProb_fb m hm rank hrank, if_neg]
      intro hin
      exact hmat ⟨e, hin, (Finset.mem_filter.1 he).2⟩
    rw [h0]
    unfold sellerService
    apply Finset.sum_nonneg
    intro e _
    rw [edgeProb_fb m hm rank hrank]
    split_ifs <;> norm_num

theorem fb_inPolytope (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (hI : ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m)) :
    InPolytope m (fbAlloc m rank) where
  nonneg t _ M := by unfold fbAlloc; split_ifs <;> norm_num
  feasible t _ M hM := by
    unfold fbAlloc; rw [if_neg]; rintro rfl; exact hM (fb_mem m hm rank hrank t)
  sum_one t _ := by
    unfold fbAlloc; rw [Finset.sum_ite_eq']; simp [fb_mem m hm rank hrank t]
  buyer_mono i v _ v' _ hvv := integral_mono (hI _) (hI _) fun t => fb_buyer_mono m hm rank hrank t i v v' hvv
  seller_anti j c _ c' _ hcc := integral_mono (hI _) (hI _) fun t => fb_seller_anti m hm rank hrank t j c c' hcc

/-! ### A cardinality-first tie order -/

noncomputable def cardRank : Finset (B × S) → ℕ := fun M =>
  M.card * Fintype.card (Finset (B × S)) + (Fintype.equivFin (Finset (B × S)) M : ℕ)

theorem cardRank_spec (m : Market B S) : IsCardTieOrder m cardRank := by
  have hlt : ∀ X : Finset (B × S), (Fintype.equivFin (Finset (B × S)) X : ℕ) <
      Fintype.card (Finset (B × S)) := fun X => (Fintype.equivFin _ X).isLt
  constructor
  · intro M _ M' _ h
    have e1 := congrArg (· % Fintype.card (Finset (B × S))) h
    simp only [cardRank] at e1
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt _), Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt _)] at e1
    exact (Fintype.equivFin _).injective (Fin.ext e1)
  · intro M _ M' _ hc
    unfold cardRank
    have h1 := hlt M
    have h2 : (M.card + 1) * Fintype.card (Finset (B × S)) ≤ M'.card * Fintype.card (Finset (B × S)) :=
      Nat.mul_le_mul_right _ hc
    nlinarith

theorem gCoeff_zero : gCoeff 0 = 1 := by
  simp [gCoeff, betaFn]

theorem clause1 (α : ℝ) (hα : 0 ≤ α) (m : Market B S) (hm : IsUnitMarket m)
    (hfs : IsFiniteSupportMarket m) (_hpos : 0 < firstBestGFT m) :
    ∃ q, InPolytope m q ∧ gCoeff α * firstBestGFT m ≤ ordGFT m q + α * virtGFT m q := by
  obtain ⟨_, hI⟩ := finiteSupport_ae_integrable m hm hfs
  have hrank := cardRank_spec (B := B) (S := S) m
  rcases eq_or_lt_of_le hα with rfl | hα'
  · refine ⟨fbAlloc m cardRank, fb_inPolytope m hm.1 cardRank hrank.1 hI, ?_⟩
    rw [gCoeff_zero, ordGFT_fb m hm.1 cardRank hrank.1]
    simp
  · exact ⟨qAlpha m cardRank α, lemma_4_8 m hm hfs cardRank hrank α hα',
      (lemma_4_9 m hm hfs cardRank hrank α hα').1⟩

theorem ord_le_fb (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (q : Profile B S → Finset (B × S) → ℝ) (hq : InPolytope m q) :
    ordGFT m q ≤ firstBestGFT m := by
  obtain ⟨hae, hI⟩ := finiteSupport_ae_integrable m hm hfs
  unfold ordGFT firstBestGFT
  refine integral_mono_ae (hI _) (hI _) ?_
  filter_upwards [hae] with t ht
  have hsupp := ht.1
  have key : ∑ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m q t e =
      ∑ M ∈ m.family, q t M * gft M t := by
    unfold edgeProb
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [gft, Finset.mul_sum]
    have hsub := Comb.family_subset_edges m hm.1 hM
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [key]
  have hne : Nonempty m.family := ⟨⟨_, Comb.AuxC.empty_mem m hm.1⟩⟩
  calc ∑ M ∈ m.family, q t M * gft M t
      ≤ ∑ M ∈ m.family, q t M * ⨆ M : m.family, gft (M : Finset (B × S)) t := by
        refine Finset.sum_le_sum fun M hM => mul_le_mul_of_nonneg_left ?_ (hq.nonneg t hsupp M)
        exact le_ciSup (f := fun M : m.family => gft (M : Finset (B × S)) t)
          (Set.finite_range _).bddAbove ⟨M, hM⟩
    _ = ⨆ M : m.family, gft (M : Finset (B × S)) t := by
        rw [← Finset.sum_mul, hq.sum_one t hsupp, one_mul]

end SecondBestMatch.L55Aux

open MeasureTheory Set Filter Topology

namespace SecondBestMatch.L55Aux

noncomputable def hf (L z x : ℝ) : ℝ := (x * (L - x)) ^ (z - 1)

section
variable {L z : ℝ}

lemma hf_split {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) : hf L z x = x ^ (z - 1) * (L - x) ^ (z - 1) :=
  Real.mul_rpow hx0 (by linarith)

lemma hf_symm (x : ℝ) : hf L z (L - x) = hf L z x := by
  unfold hf; ring_nf

lemma hf_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) : 0 ≤ hf L z x :=
  Real.rpow_nonneg (mul_nonneg hx0 (by linarith)) _

lemma hf_ii02 (hz0 : 0 < z) (hL : 4 ≤ L) : IntervalIntegrable (hf L z) volume 0 2 := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (z - 1)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : ContinuousOn (fun x : ℝ => (L - x) ^ (z - 1)) (uIcc 0 2) := by
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    left; linarith [hx.2]
  refine (h1.mul_continuousOn h2).congr ?_
  intro x hx
  rw [uIoc_of_le (by norm_num)] at hx
  exact (hf_split hx.1.le (by linarith [hx.2])).symm

lemma hf_iiL (hz0 : 0 < z) (hL : 4 ≤ L) : IntervalIntegrable (hf L z) volume (L - 2) L := by
  have := (hf_ii02 hz0 hL).comp_sub_left L
  simp only [hf_symm, sub_zero] at this
  exact this.symm

lemma hf_anti (hz1 : z < 1) (n : ℕ) (hLn : L = 2 * n + 4) :
    AntitoneOn (hf L z) (Icc 2 (2 + n)) := by
  intro x hx y hy hxy
  unfold hf
  refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
  · have := hx.1; have := hx.2; apply mul_pos <;> linarith
  · have := hy.2; nlinarith

lemma hf_mono (hz1 : z < 1) (n : ℕ) (hLn : L = 2 * n + 4) :
    MonotoneOn (hf L z) (Icc ((n : ℝ) + 2) ((n : ℝ) + 2 + n)) := by
  intro x hx y hy hxy
  unfold hf
  refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
  · have := hy.1; have := hy.2; apply mul_pos <;> linarith
  · have := hx.1; nlinarith

lemma hf_tail (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) (hLn : L = 2 * n + 4) :
    ∫ x in (0:ℝ)..2, hf L z x ≤ ((n : ℝ) + 2) ^ (z - 1) * (2 ^ z / z) := by
  have hL : 4 ≤ L := by rw [hLn]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hr : IntervalIntegrable (fun x : ℝ => ((n : ℝ) + 2) ^ (z - 1) * x ^ (z - 1)) volume 0 2 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hle := intervalIntegral.integral_mono_on (by norm_num) (hf_ii02 hz0 hL) hr (fun x hx => by
    rw [hf_split hx.1 (by linarith [hx.2]), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.1 _)
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [hLn]; linarith [hx.2])
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [show z - 1 + 1 = z by ring, Real.zero_rpow hz0.ne']
  simp

lemma hf_sum (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) (hLn : L = 2 * n + 4) :
    ∫ x in (2:ℝ)..(L - 2), hf L z x ≤ ∑ j ∈ Finset.range (2 * n + 1), hf L z ((j : ℝ) + 2) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hA := hf_anti hz1 n hLn
  have hM := hf_mono hz1 n hLn
  have i1 := hA.integral_le_sum
  have i2 := hM.integral_le_sum
  have ii1 : IntervalIntegrable (hf L z) volume 2 (2 + n) :=
    (hA.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have ii2 : IntervalIntegrable (hf L z) volume ((n:ℝ) + 2) ((n:ℝ) + 2 + n) :=
    (hM.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have e1 : (2:ℝ) + n = (n:ℝ) + 2 := by ring
  have e2 : (n:ℝ) + 2 + n = L - 2 := by rw [hLn]; ring
  rw [e1] at ii1 i1
  rw [e2] at ii2 i2
  rw [← intervalIntegral.integral_add_adjacent_intervals ii1 ii2]
  rw [show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have h0 : 0 ≤ hf L z ((↑(n + 0) : ℝ) + 2) := hf_nonneg (by positivity) (by push_cast; linarith)
  have s1 : ∑ i ∈ Finset.range n, hf L z (2 + (i : ℝ)) = ∑ j ∈ Finset.range n, hf L z ((j : ℝ) + 2) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have s2 : ∑ i ∈ Finset.range n, hf L z ((n : ℝ) + 2 + ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range n, hf L z (((n + (i + 1) : ℕ) : ℝ) + 2) :=
    Finset.sum_congr rfl fun i _ => by push_cast; ring_nf
  linarith

lemma hf_total (hL : 0 < L) :
    ∫ x in (0:ℝ)..L, hf L z x = L * (L ^ (z - 1) * L ^ (z - 1)) * betaFn z z := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (hf L z) hL.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have h2 : ∫ x in (0:ℝ)..1, hf L z (L * x) =
      ∫ x in (0:ℝ)..1, (L ^ (z - 1) * L ^ (z - 1)) * (x ^ (z - 1) * (1 - x) ^ (z - 1)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    unfold hf
    rw [show L * x * (L - L * x) = (L * L) * (x * (1 - x)) by ring,
      Real.mul_rpow (by positivity) (mul_nonneg hx.1 (by linarith [hx.2])),
      Real.mul_rpow hL.le hL.le, Real.mul_rpow hx.1 (by linarith [hx.2])]
  rw [h2, intervalIntegral.integral_const_mul] at h
  unfold betaFn
  field_simp at h ⊢
  linarith

theorem riemann (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) (hLn : L = 2 * n + 4) :
    L * (L ^ (z - 1) * L ^ (z - 1)) * betaFn z z - 2 * (((n : ℝ) + 2) ^ (z - 1) * (2 ^ z / z)) ≤
      ∑ j ∈ Finset.range (2 * n + 1), hf L z ((j : ℝ) + 2) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 4 ≤ L := by rw [hLn]; linarith
  have hmid : IntervalIntegrable (hf L z) volume 2 (L - 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const ((continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
      fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    left; have := hx.1; have := hx.2
    exact (mul_pos (by linarith) (by linarith)).ne'
  have htot := hf_total (z := z) (by linarith : 0 < L)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_ii02 hz0 hL)
    (hmid.trans (hf_iiL hz0 hL)),
    ← intervalIntegral.integral_add_adjacent_intervals hmid (hf_iiL hz0 hL)] at htot
  have hsym : ∫ x in (L - 2)..L, hf L z x = ∫ x in (0:ℝ)..2, hf L z x := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2) (hf L z) L
    simp only [hf_symm, sub_zero] at this
    exact this.symm
  have ht := hf_tail hz0 hz1 n hLn
  have hs := hf_sum hz0 hz1 n hLn
  linarith

end

end SecondBestMatch.L55Aux

open MeasureTheory Set MatchingGFT.TightE
namespace SecondBestMatch.L55Aux
open Classical

noncomputable def dsum {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → X) :
    Measure X :=
  ∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (a k)

lemma dsum_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → X) (A : Set X) :
    dsum s w a A = ∑ k ∈ s, ENNReal.ofReal (w k) * A.indicator 1 (a k) := by
  unfold dsum
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

lemma dsum_real {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ι → X) (A : Set X) :
    (dsum s w a).real A = ∑ k ∈ s, if a k ∈ A then w k else 0 := by
  rw [Measure.real, dsum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : a k ∈ A
    · simp [h, ENNReal.toReal_ofReal (hw k)]
    · simp [h]
  · intro k _
    by_cases h : a k ∈ A <;> simp [h]

instance dsum_finite {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → X) :
    IsFiniteMeasure (dsum s w a) := by
  refine ⟨?_⟩
  unfold dsum
  rw [Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 fun k _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma integrable_dsum {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (a : ι → X) (f : X → ℝ) : Integrable f (dsum s w a) := by
  unfold dsum
  refine integrable_finsetSum_measure.2 fun k _ => ?_
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (integrable_const (f (a k))).congr (ae_eq_dirac f).symm

lemma integral_dsum {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ι → X) (f : X → ℝ) :
    ∫ x, f x ∂dsum s w a = ∑ k ∈ s, w k * f (a k) := by
  unfold dsum
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), smul_eq_mul]
  · intro k _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_const (f (a k))).congr (ae_eq_dirac f).symm

lemma pi_dsum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ) (A : Set (Fin 1 → ℝ)) (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin 1 => dsum s w a) A =
      ∑ k ∈ s, ENNReal.ofReal (w k) * A.indicator 1 (fun _ : Fin 1 => a k) := by
  have hmp := (measurePreserving_funUnique (dsum s w a) (Fin 1)).symm
  refine (hmp.measure_preimage_equiv A).symm.trans ?_
  rw [dsum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1

def pt (x y : ℝ) : Profile (Fin 1) (Fin 1) := (fun _ => x, fun _ => y)

lemma typeMeasure_eq (m : Market (Fin 1) (Fin 1)) (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (a b : ℕ → ℝ) (hb : ∀ i, m.buyerLaw i = dsum s w a) (hs : ∀ j, m.sellerLaw j = dsum s w b) :
    typeMeasure m = dsum (s ×ˢ s) (fun p => w p.1 * w p.2) (fun p => pt (a p.1) (b p.2)) := by
  have e1 : m.buyerLaw = fun _ => dsum s w a := funext hb
  have e2 : m.sellerLaw = fun _ => dsum s w b := funext hs
  unfold typeMeasure buyerMeasure sellerMeasure
  rw [e1, e2]
  refine Measure.prod_eq fun A C hA hC => ?_
  rw [pi_dsum s w a A hA, pi_dsum s w b C hC, dsum_apply, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.ofReal_mul (hw k)]
  simp only [pt, Set.indicator, Set.mem_prod, Pi.one_apply]
  split_ifs <;> simp_all [mul_comm]

end SecondBestMatch.L55Aux

open MeasureTheory Set MatchingGFT.TightE
namespace SecondBestMatch.L55Aux
open Classical

noncomputable def Tt (N : ℕ) (z : ℝ) (k : ℕ) : ℝ := if k ≤ N then ((k : ℝ) + 1) ^ (z - 1) else 0
noncomputable def wt (N : ℕ) (z : ℝ) (k : ℕ) : ℝ := Tt N z k - Tt N z (k + 1)
noncomputable def av (N : ℕ) (k : ℕ) : ℝ := (k : ℝ) / N
noncomputable def bv (N : ℕ) (k : ℕ) : ℝ := 1 - (k : ℝ) / N

section
variable {N : ℕ} {z : ℝ}

lemma Tt_of_le {k : ℕ} (hk : k ≤ N) : Tt N z k = ((k : ℝ) + 1) ^ (z - 1) := if_pos hk
lemma Tt_of_gt {k : ℕ} (hk : N < k) : Tt N z k = 0 := if_neg (by omega)

lemma wt_pos (hz : z < 1) {k : ℕ} (hk : k ≤ N) : 0 < wt N z k := by
  unfold wt
  rw [Tt_of_le hk]
  rcases Nat.lt_or_ge k N with h | h
  · rw [Tt_of_le (by omega : k + 1 ≤ N)]
    have : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [this, sub_pos]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
  · rw [Tt_of_gt (by omega : N < k + 1), sub_zero]; positivity

lemma wt_nonneg (hz : z < 1) (k : ℕ) : 0 ≤ wt N z k := by
  rcases Nat.lt_or_ge N k with h | h
  · unfold wt; rw [Tt_of_gt h, Tt_of_gt (by omega)]; simp
  · exact (wt_pos hz h).le

lemma sum_Ico_wt (k : ℕ) (hk : k ≤ N + 1) : ∑ j ∈ Finset.Ico k (N + 1), wt N z j = Tt N z k := by
  have h := Finset.sum_range_sub' (fun i => Tt N z (k + i)) (N + 1 - k)
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [wt]
  have e : k + (N + 1 - k) = N + 1 := by omega
  rw [show (∑ x ∈ Finset.range (N + 1 - k), (Tt N z (k + x) - Tt N z (k + x + 1))) =
    ∑ x ∈ Finset.range (N + 1 - k), (Tt N z (k + x) - Tt N z (k + (x + 1))) from rfl, h, e,
    Tt_of_gt (by omega : N < N + 1), add_zero, sub_zero]

lemma sum_wt : ∑ j ∈ Finset.range (N + 1), wt N z j = 1 := by
  rw [Finset.range_eq_Ico, sum_Ico_wt 0 (by omega), Tt_of_le (Nat.zero_le _)]; simp

lemma tail_wt (k : ℕ) (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N + 1), if k < j then wt N z j else 0) = Tt N z (k + 1) := by
  rw [← Finset.sum_filter]
  have : (Finset.range (N + 1)).filter (fun j => k < j) = Finset.Ico (k + 1) (N + 1) := by
    ext j; simp [Finset.mem_Ico]; omega
  rw [this, sum_Ico_wt (k + 1) (by omega)]

lemma sbp (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * (f k - f (k + 1)) =
      ∑ j ∈ Finset.range n, f (j + 1) - n * f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

lemma sum_wt_mul :
    ∑ k ∈ Finset.range (N + 1), wt N z k * k = ∑ j ∈ Finset.range N, Tt N z (j + 1) := by
  have h := sbp (Tt N z) (N + 1)
  simp only [wt]
  rw [show (∑ k ∈ Finset.range (N + 1), (Tt N z k - Tt N z (k + 1)) * (k : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (Tt N z k - Tt N z (k + 1)) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h, Finset.sum_range_succ,
    Tt_of_gt (by omega : N < N + 1)]
  ring

lemma rpow_succ_sub_le (hz0 : 0 < z) (hz1 : z < 1) {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ z - x ^ z ≤ z * x ^ (z - 1) := by
  have hx0 : 0 < x := by linarith
  have h1 : x + 1 = x * (1 + 1 / x) := by field_simp
  have hx1 : (0:ℝ) ≤ 1 / x := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (s := 1 / x) (by linarith) hz0.le hz1.le
  rw [h1, Real.mul_rpow hx0.le (by positivity), Real.rpow_sub_one hx0.ne']
  have : x ^ z * (1 + 1 / x) ^ z ≤ x ^ z * (1 + z * (1 / x)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  calc x ^ z * (1 + 1 / x) ^ z - x ^ z ≤ x ^ z * (1 + z * (1 / x)) - x ^ z := by linarith
    _ = z * (x ^ z / x) := by field_simp; ring

lemma sum_Tt_lower (hz0 : 0 < z) (hz1 : z < 1) :
    ((N : ℝ) + 2) ^ z - 2 ^ z ≤ z * ∑ j ∈ Finset.range N, Tt N z (j + 1) := by
  have h := Finset.sum_range_sub (fun i : ℕ => ((i : ℝ) + 2) ^ z) N
  simp only [Nat.cast_zero, zero_add] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j + 1 ≤ N := by simp at hj; omega
  rw [Tt_of_le hj']
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have := rpow_succ_sub_le hz0 hz1 (x := (j : ℝ) + 2) (by linarith)
  push_cast
  rw [show (j : ℝ) + 1 + 2 = (j : ℝ) + 2 + 1 by ring, show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
  exact this

lemma vv_cond (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    (k : ℝ) * wt N z k ≤ (1 - z) * Tt N z (k + 1) := by
  unfold wt
  rw [Tt_of_le hk.le, Tt_of_le (by omega : k + 1 ≤ N)]
  push_cast
  set r := ((k : ℝ) + 1) ^ (z - 1)
  set s := ((k : ℝ) + 1 + 1) ^ (z - 1)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : 0 < s := by positivity
  -- r = s * ((k+2)/(k+1))^(1-z)
  have hu : r = s * (1 + 1 / ((k : ℝ) + 1)) ^ (1 - z) := by
    have e : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by field_simp
    rw [e, Real.div_rpow (by positivity) (by positivity)]
    simp only [r, s]
    rw [mul_div_assoc', ← Real.rpow_add (by positivity)]
    rw [show z - 1 + (1 - z) = 0 by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg (by positivity), neg_sub]
  have hb := rpow_one_add_le_one_add_mul_self (s := 1 / ((k : ℝ) + 1))
    (by have : (0:ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith) (by linarith : (0:ℝ) ≤ 1 - z) (by linarith : 1 - z ≤ (1:ℝ))
  have hr : r ≤ s * (1 + (1 - z) * (1 / ((k : ℝ) + 1))) := by
    rw [hu]; exact mul_le_mul_of_nonneg_left hb hs.le
  have hkk : (k : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have : (k : ℝ) * (r - s) ≤ (1 - z) * s * ((k : ℝ) * (1 / ((k : ℝ) + 1))) := by
    have := mul_le_mul_of_nonneg_left hr hk0
    have e : (k : ℝ) * (s * (1 + (1 - z) * (1 / ((k : ℝ) + 1)))) =
      (k : ℝ) * s + (1 - z) * s * ((k : ℝ) * (1 / ((k : ℝ) + 1))) := by ring
    rw [e] at this
    linarith
  calc (k : ℝ) * (r - s) ≤ (1 - z) * s * ((k : ℝ) * (1 / ((k : ℝ) + 1))) := this
    _ ≤ (1 - z) * s * 1 := by
        apply mul_le_mul_of_nonneg_left hkk; have : 0 ≤ 1 - z := by linarith
        positivity
    _ = (1 - z) * s := by ring

end

end SecondBestMatch.L55Aux

open MeasureTheory Set MatchingGFT.TightE
namespace SecondBestMatch.L55Aux
open Classical

section dl
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type*}

lemma dsum_eq_univ (s : Finset ι) (w : ι → ℝ) (a : ι → X) (A : Set X) (h : ∀ k ∈ s, a k ∈ A) :
    dsum s w a A = dsum s w a univ := by
  rw [dsum_apply, dsum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [Set.indicator, h k hk]

lemma dsum_univ (s : Finset ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ι → X) :
    dsum s w a univ = ENNReal.ofReal (∑ k ∈ s, w k) := by
  rw [dsum_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ => hw k)]
  simp

lemma dsum_eq_zero (s : Finset ι) (w : ι → ℝ) (a : ι → X) (A : Set X) (h : ∀ k ∈ s, a k ∉ A) :
    dsum s w a A = 0 := by
  rw [dsum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp [Set.indicator, h k hk]

lemma dsum_single_pos (s : Finset ι) (w : ι → ℝ) (a : ι → X) {k : ι} (hk : k ∈ s) (hwk : 0 < w k) :
    0 < dsum s w a {a k} := by
  rw [dsum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun j => ENNReal.ofReal (w j) * ({a k} : Set X).indicator 1 (a j)) (fun _ _ => bot_le) hk)
  simp [hwk]

lemma mem_atoms_dsum (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ) {x : ℝ} (hx : x ∈ atoms (dsum s w a)) :
    ∃ k ∈ s, a k = x := by
  by_contra h
  push Not at h
  have h0 : dsum s w a {x} = 0 := dsum_eq_zero s w a {x} (fun k hk => by simpa using h k hk)
  exact hx.ne' h0

end dl

noncomputable def mu (N : ℕ) (z : ℝ) : Measure ℝ := dsum (Finset.range (N + 1)) (wt N z) (av N)
noncomputable def nu (N : ℕ) (z : ℝ) : Measure ℝ := dsum (Finset.range (N + 1)) (wt N z) (bv N)

noncomputable def mkt (N : ℕ) (z : ℝ) : Market (Fin 1) (Fin 1) where
  edges := {(0, 0)}
  family := {∅, {(0, 0)}}
  buyerLaw := fun _ => mu N z
  sellerLaw := fun _ => nu N z

section inst
variable {N : ℕ} {z : ℝ}

lemma mkt_edges : (mkt N z).edges = {(0, 0)} := rfl
lemma mkt_family : (mkt N z).family = {∅, {(0, 0)}} := rfl
lemma mkt_buyer (i : Fin 1) : (mkt N z).buyerLaw i = mu N z := rfl
lemma mkt_seller (j : Fin 1) : (mkt N z).sellerLaw j = nu N z := rfl

lemma av_lt (hN : 0 < N) {j k : ℕ} : av N j < av N k ↔ j < k := by
  unfold av
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hN), Nat.cast_lt]

lemma av_inj (hN : 0 < N) {j k : ℕ} : av N j = av N k ↔ j = k := by
  unfold av
  rw [div_left_inj' (by exact_mod_cast hN.ne'), Nat.cast_inj]

lemma bv_lt (hN : 0 < N) {j k : ℕ} : bv N j < bv N k ↔ k < j := by
  unfold bv
  rw [sub_lt_sub_iff_left]
  exact av_lt hN

lemma av_succ (hN : 0 < N) (k : ℕ) : av N (k + 1) = av N k + 1 / N := by
  unfold av; push_cast; rw [add_div]

lemma av_mono {j k : ℕ} (h : j ≤ k) : av N j ≤ av N k := by
  unfold av
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)

lemma av_top (hN : 0 < N) : av N N = 1 := by
  unfold av; exact div_self (by exact_mod_cast hN.ne')

lemma bv_eq (k : ℕ) : bv N k = 1 - av N k := rfl

lemma mu_real (hz1 : z < 1) (A : Set ℝ) :
    (mu N z).real A = ∑ j ∈ Finset.range (N + 1), if av N j ∈ A then wt N z j else 0 :=
  dsum_real _ _ (wt_nonneg hz1) _ _

lemma nu_real (hz1 : z < 1) (A : Set ℝ) :
    (nu N z).real A = ∑ j ∈ Finset.range (N + 1), if bv N j ∈ A then wt N z j else 0 :=
  dsum_real _ _ (wt_nonneg hz1) _ _

lemma mu_real_single (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (mu N z).real {av N k} = wt N z k := by
  rw [mu_real hz1]
  simp only [Set.mem_singleton_iff, av_inj hN]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

lemma nu_real_single (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (nu N z).real {bv N k} = wt N z k := by
  rw [nu_real hz1]
  have : ∀ j, bv N j = bv N k ↔ j = k := fun j => by
    unfold bv; rw [sub_right_inj]; exact av_inj hN
  simp only [Set.mem_singleton_iff, this]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

lemma mu_real_Ioi (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (mu N z).real (Ioi (av N k)) = Tt N z (k + 1) := by
  rw [mu_real hz1]
  simp only [Set.mem_Ioi, av_lt hN]
  exact tail_wt k hk

lemma nu_real_Iio (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) :
    (nu N z).real (Iio (bv N k)) = Tt N z (k + 1) := by
  rw [nu_real hz1]
  simp only [Set.mem_Iio, bv_lt hN]
  exact tail_wt k hk

lemma av_atom (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) : av N k ∈ atoms (mu N z) :=
  dsum_single_pos _ _ _ (Finset.mem_range.2 (by omega)) (wt_pos hz1 hk)

lemma bv_atom (hz1 : z < 1) {k : ℕ} (hk : k ≤ N) : bv N k ∈ atoms (nu N z) :=
  dsum_single_pos _ _ _ (Finset.mem_range.2 (by omega)) (wt_pos hz1 hk)

lemma sInf_ge (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    av N k + 1 / N ≤ sInf (atoms (mu N z) ∩ Ioi (av N k)) := by
  apply le_csInf (Set.nonempty_of_mem (show av N (k + 1) ∈ atoms (mu N z) ∩ Ioi (av N k) from
    ⟨av_atom hz1 (by omega), (av_lt hN).2 (by omega)⟩))
  rintro x ⟨hx, hxk⟩
  obtain ⟨j, -, rfl⟩ := mem_atoms_dsum (Finset.range (N + 1)) (wt N z) (av N) hx
  have hkj : k < j := (av_lt hN).1 hxk
  rw [← av_succ hN]
  exact av_mono (by omega)

lemma sSup_le' (hN : 0 < N) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    sSup (atoms (nu N z) ∩ Iio (bv N k)) ≤ bv N k - 1 / N := by
  apply csSup_le (Set.nonempty_of_mem (show bv N (k + 1) ∈ atoms (nu N z) ∩ Iio (bv N k) from
    ⟨bv_atom hz1 (by omega), (bv_lt hN).2 (by omega)⟩))
  rintro x ⟨hx, hxk⟩
  obtain ⟨j, -, rfl⟩ := mem_atoms_dsum (Finset.range (N + 1)) (wt N z) (bv N) hx
  have hkj : k < j := (bv_lt hN).1 hxk
  rw [bv_eq, bv_eq]
  have := av_mono (N := N) (show k + 1 ≤ j by omega)
  rw [av_succ hN] at this
  linarith

lemma key_ratio (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    (1 + (1 - z) / z) * av N k ≤ (1 - z) / z * (1 / N * Tt N z (k + 1) / wt N z k) := by
  have hw := wt_pos (N := N) hz1 hk.le
  have hv := vv_cond (N := N) hz0 hz1 hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (1 + (1 - z) / z) * av N k = ((k : ℝ) * wt N z k) * (1 / (z * N * wt N z k)) := by
    unfold av; field_simp; ring
  have e2 : (1 - z) / z * (1 / N * Tt N z (k + 1) / wt N z k) =
      ((1 - z) * Tt N z (k + 1)) * (1 / (z * N * wt N z k)) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

lemma A_lt (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    av N k + (1 - z) / z * discVirtualValue (mu N z) (av N k) ≤ 0 := by
  unfold discVirtualValue
  rw [mu_real_Ioi hN hz1 hk.le, mu_real_single hN hz1 hk.le]
  have hD := sInf_ge hN hz1 hk
  have hT : 0 ≤ Tt N z (k + 1) := by
    rw [Tt_of_le (by omega)]; positivity
  have hw := wt_pos (N := N) hz1 hk.le
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have h1 : 1 / N * Tt N z (k + 1) / wt N z k ≤
      (sInf (atoms (mu N z) ∩ Ioi (av N k)) - av N k) * Tt N z (k + 1) / wt N z k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT) hw.le
  have h2 := key_ratio hN hz0 hz1 hk
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  nlinarith

lemma A_top (hN : 0 < N) (hz1 : z < 1) :
    av N N + (1 - z) / z * discVirtualValue (mu N z) (av N N) = 1 + (1 - z) / z := by
  unfold discVirtualValue
  rw [mu_real_Ioi hN hz1 le_rfl, Tt_of_gt (by omega : N < N + 1), av_top hN]
  simp

lemma B_lt (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k : ℕ} (hk : k < N) :
    1 + (1 - z) / z ≤ bv N k + (1 - z) / z * discVirtualCost (nu N z) (bv N k) := by
  unfold discVirtualCost
  rw [nu_real_Iio hN hz1 hk.le, nu_real_single hN hz1 hk.le]
  have hD := sSup_le' hN hz1 hk
  have hT : 0 ≤ Tt N z (k + 1) := by
    rw [Tt_of_le (by omega)]; positivity
  have hw := wt_pos (N := N) hz1 hk.le
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have h1 : 1 / N * Tt N z (k + 1) / wt N z k ≤
      (bv N k - sSup (atoms (nu N z) ∩ Iio (bv N k))) * Tt N z (k + 1) / wt N z k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT) hw.le
  have h2 := key_ratio hN hz0 hz1 hk
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  rw [bv_eq] at h3 ⊢
  nlinarith

lemma B_top (hN : 0 < N) (hz1 : z < 1) :
    bv N N + (1 - z) / z * discVirtualCost (nu N z) (bv N N) = 0 := by
  unfold discVirtualCost
  rw [nu_real_Iio hN hz1 le_rfl, Tt_of_gt (by omega : N < N + 1), bv_eq, av_top hN]
  simp

lemma ell_le (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    (av N k + (1 - z) / z * discVirtualValue (mu N z) (av N k)) -
      (bv N l + (1 - z) / z * discVirtualCost (nu N z) (bv N l)) ≤
      if (k, l) = (N, N) then 1 + (1 - z) / z else 0 := by
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  have hB : 0 ≤ bv N l + (1 - z) / z * discVirtualCost (nu N z) (bv N l) := by
    rcases Nat.lt_or_ge l N with h | h
    · linarith [B_lt hN hz0 hz1 h]
    · rw [show l = N by omega, B_top hN hz1]
  rcases Nat.lt_or_ge k N with h | h
  · have := A_lt hN hz0 hz1 h
    rw [if_neg (by intro e; simp at e; omega)]
    linarith
  · have hkN : k = N := by omega
    rw [hkN, A_top hN hz1]
    rcases Nat.lt_or_ge l N with h' | h'
    · rw [if_neg (by intro e; simp at e; omega)]
      linarith [B_lt hN hz0 hz1 h']
    · have hlN : l = N := by omega
      rw [hlN, if_pos rfl, B_top hN hz1]; simp

end inst

end SecondBestMatch.L55Aux

open MeasureTheory Set MatchingGFT.TightE
namespace SecondBestMatch.L55Aux
open Classical

section asm
variable {N : ℕ} {z : ℝ}

lemma typeM (hz1 : z < 1) : typeMeasure (mkt N z) =
    dsum (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p => wt N z p.1 * wt N z p.2)
      (fun p => pt (av N p.1) (bv N p.2)) :=
  typeMeasure_eq (mkt N z) (Finset.range (N + 1)) (wt N z) (wt_nonneg hz1) (av N) (bv N)
    (fun _ => rfl) (fun _ => rfl)

lemma w2_nonneg (hz1 : z < 1) (p : ℕ × ℕ) : 0 ≤ wt N z p.1 * wt N z p.2 :=
  mul_nonneg (wt_nonneg hz1 _) (wt_nonneg hz1 _)

lemma lag_eq (hz1 : z < 1) (q : Profile (Fin 1) (Fin 1) → Finset (Fin 1 × Fin 1) → ℝ) (α : ℝ) :
    ordGFT (mkt N z) q + α * virtGFT (mkt N z) q =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), wt N z p.1 * wt N z p.2 *
        (((av N p.1 + α * discVirtualValue (mu N z) (av N p.1)) -
          (bv N p.2 + α * discVirtualCost (nu N z) (bv N p.2))) *
          edgeProb (mkt N z) q (pt (av N p.1) (bv N p.2)) (0, 0)) := by
  unfold ordGFT virtGFT
  rw [typeM hz1, integral_dsum _ _ (w2_nonneg hz1), integral_dsum _ _ (w2_nonneg hz1),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [mkt_edges, Finset.sum_singleton, mkt_buyer, mkt_seller]
  simp only [pt]
  ring

lemma supp_prof {k l : ℕ} (hz1 : z < 1) (hk : k ≤ N) (hl : l ≤ N) :
    IsSupportProfile (mkt N z) (pt (av N k) (bv N l)) :=
  ⟨fun _ => av_atom hz1 hk, fun _ => bv_atom hz1 hl⟩

lemma eP_bounds (q : Profile (Fin 1) (Fin 1) → Finset (Fin 1 × Fin 1) → ℝ) (hq : InPolytope (mkt N z) q)
    (t : Profile (Fin 1) (Fin 1)) (ht : IsSupportProfile (mkt N z) t) :
    0 ≤ edgeProb (mkt N z) q t (0, 0) ∧ edgeProb (mkt N z) q t (0, 0) ≤ 1 := by
  unfold edgeProb
  refine ⟨Finset.sum_nonneg fun M _ => hq.nonneg t ht M, ?_⟩
  rw [← hq.sum_one t ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun M _ _ => hq.nonneg t ht M)

lemma lag_le (hN : 0 < N) (hz0 : 0 < z) (hz1 : z < 1)
    (q : Profile (Fin 1) (Fin 1) → Finset (Fin 1 × Fin 1) → ℝ) (hq : InPolytope (mkt N z) q) :
    ordGFT (mkt N z) q + (1 - z) / z * virtGFT (mkt N z) q ≤ (1 + (1 - z) / z) * wt N z N ^ 2 := by
  have hα : 0 ≤ (1 - z) / z := div_nonneg (by linarith) hz0.le
  rw [lag_eq hz1]
  calc _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), wt N z p.1 * wt N z p.2 *
        (if p = (N, N) then 1 + (1 - z) / z else 0) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (w2_nonneg hz1 p)
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        have hk : p.1 ≤ N := by omega
        have hl : p.2 ≤ N := by omega
        have he := ell_le hN hz0 hz1 hk hl
        obtain ⟨e0, e1⟩ := eP_bounds q hq _ (supp_prof hz1 hk hl)
        rw [Prod.mk.eta] at he
        split_ifs at he ⊢ with h
        · nlinarith
        · nlinarith
    _ = (1 + (1 - z) / z) * wt N z N ^ 2 := by
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq', if_pos (by simp)]
        ring

noncomputable def dl (k : ℕ) : ℝ := if k = N then 1 else 0

lemma fb_term (hN : 0 < N) {k l : ℕ} :
    dl (N := N) k * av N l + dl (N := N) l * av N k - dl (N := N) k * dl (N := N) l ≤
      ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
  have hb : BddAbove (Set.range fun M : (mkt N z).family =>
      gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l))) := (Set.finite_range _).bddAbove
  have h0 : (0 : ℝ) ≤ ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
    have := le_ciSup hb ⟨∅, by simp [mkt_family]⟩
    simpa [gft] using this
  have h1 : av N k - bv N l ≤
      ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
    have := le_ciSup hb ⟨{(0, 0)}, by simp [mkt_family]⟩
    simpa [gft, pt] using this
  have hbv : bv N l = 1 - av N l := bv_eq l
  unfold dl
  by_cases hk : k = N <;> by_cases hl : l = N
  · have hak : av N k = 1 := by rw [hk]; exact av_top hN
    have hal : av N l = 1 := by rw [hl]; exact av_top hN
    rw [if_pos hk, if_pos hl]; linarith
  · have hak : av N k = 1 := by rw [hk]; exact av_top hN
    rw [if_pos hk, if_neg hl]; linarith
  · have hal : av N l = 1 := by rw [hl]; exact av_top hN
    rw [if_neg hk, if_pos hl]; linarith
  · rw [if_neg hk, if_neg hl]; linarith

lemma fb_ge (hN : 0 < N) (hz1 : z < 1) :
    2 * wt N z N * (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) - wt N z N ^ 2 ≤
      firstBestGFT (mkt N z) := by
  have hd : ∑ k ∈ Finset.range (N + 1), wt N z k * dl (N := N) k = wt N z N := by
    simp [dl, Finset.mem_range]
  unfold firstBestGFT
  rw [typeM hz1, integral_dsum _ _ (w2_nonneg hz1)]
  calc _ = (∑ k ∈ Finset.range (N + 1), wt N z k * dl (N := N) k) *
          (∑ l ∈ Finset.range (N + 1), wt N z l * av N l) +
        (∑ k ∈ Finset.range (N + 1), wt N z k * av N k) *
          (∑ l ∈ Finset.range (N + 1), wt N z l * dl (N := N) l) -
        (∑ k ∈ Finset.range (N + 1), wt N z k * dl (N := N) k) *
          (∑ l ∈ Finset.range (N + 1), wt N z l * dl (N := N) l) := by rw [hd]; ring
    _ = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), wt N z p.1 * wt N z p.2 *
          (dl (N := N) p.1 * av N p.2 + dl (N := N) p.2 * av N p.1 - dl (N := N) p.1 * dl (N := N) p.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ _ := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (fb_term hN) (w2_nonneg hz1 p)

lemma E_eq (hN : 0 < N) :
    ∑ k ∈ Finset.range (N + 1), wt N z k * av N k =
      (∑ j ∈ Finset.range N, Tt N z (j + 1)) / N := by
  rw [← sum_wt_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold av; ring

lemma unit_mkt (hN : 0 < N) (hz1 : z < 1) : IsUnitMarket (mkt N z) := by
  have hsum : ∀ (a : ℕ → ℝ), dsum (Finset.range (N + 1)) (wt N z) a univ = 1 := fun a => by
    rw [dsum_univ _ _ (wt_nonneg hz1), sum_wt]; simp
  have hav : ∀ k ∈ Finset.range (N + 1), av N k ∈ Icc (0 : ℝ) 1 := fun k hk => by
    rw [Finset.mem_range] at hk
    refine ⟨by unfold av; positivity, ?_⟩
    rw [← av_top hN]; exact av_mono (by omega)
  have hbv : ∀ k ∈ Finset.range (N + 1), bv N k ∈ Icc (0 : ℝ) 1 := fun k hk => by
    obtain ⟨h0, h1⟩ := hav k hk
    rw [bv_eq]; exact ⟨by linarith, by linarith⟩
  have hprob : ∀ (a : ℕ → ℝ), (∀ k ∈ Finset.range (N + 1), a k ∈ Icc (0 : ℝ) 1) →
      IsTypeLaw (dsum (Finset.range (N + 1)) (wt N z) a) := fun a ha => by
    refine ⟨⟨hsum a⟩, dsum_eq_zero _ _ _ _ fun k hk h => ?_, integrable_dsum _ _ _ _⟩
    have := (ha k hk).1
    exact absurd h (not_lt.2 this)
  refine ⟨⟨?_, ⟨∅, by simp [mkt_family]⟩, ?_, fun _ => hprob _ hav, fun _ => hprob _ hbv⟩,
    fun _ => ?_, fun _ => ?_⟩
  · intro M _
    refine ⟨?_, fun e _ e' _ _ => Subsingleton.elim e e'⟩
    intro x _
    rw [mkt_edges, Finset.mem_singleton]; exact Subsingleton.elim _ _
  · intro M _ M' _
    have : M' ⊆ {(0, 0)} := fun x _ => by rw [Finset.mem_singleton]; exact Subsingleton.elim _ _
    rcases Finset.subset_singleton_iff.1 this with h | h <;> simp [mkt_family, h]
  · show mu N z (Icc 0 1) = 1
    unfold mu; rw [dsum_eq_univ _ _ _ _ hav, hsum]
  · show nu N z (Icc 0 1) = 1
    unfold nu; rw [dsum_eq_univ _ _ _ _ hbv, hsum]

lemma fin_mkt : IsFiniteSupportMarket (mkt N z) := by
  refine ⟨fun _ => ⟨(Finset.range (N + 1)).image (av N), ?_⟩,
    fun _ => ⟨(Finset.range (N + 1)).image (bv N), ?_⟩⟩
  · refine dsum_eq_zero _ _ _ _ fun k hk h => h ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)
  · refine dsum_eq_zero _ _ _ _ fun k hk h => h ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)

end asm

end SecondBestMatch.L55Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.L55Aux

section fb2
variable {N : ℕ} {z : ℝ}

lemma cnt_le (hN : 0 < N) {k l : ℕ} (hl : l ≤ N) :
    (((Finset.range N).filter (fun j => j < k ∧ N - 1 - j < l)).card : ℝ) / N ≤
      ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
  have hb : BddAbove (Set.range fun M : (mkt N z).family =>
      gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l))) := (Set.finite_range _).bddAbove
  have h0 : (0 : ℝ) ≤ ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
    have := le_ciSup hb ⟨∅, by simp [mkt_family]⟩
    simpa [gft] using this
  have h1 : av N k - bv N l ≤
      ⨆ M : (mkt N z).family, gft (M : Finset (Fin 1 × Fin 1)) (pt (av N k) (bv N l)) := by
    have := le_ciSup hb ⟨{(0, 0)}, by simp [mkt_family]⟩
    simpa [gft, pt] using this
  have hc : ((Finset.range N).filter (fun j => j < k ∧ N - 1 - j < l)).card ≤ k - (N - l) := by
    calc _ ≤ (Finset.Ico (N - l) k).card := Finset.card_le_card (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
      _ = k - (N - l) := Nat.card_Ico _ _
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rcases (by omega : k - (N - l) = 0 ∨ k - (N - l) + N = k + l) with h | h
  · rw [h] at hc
    rw [Nat.le_zero.1 hc]; simpa using h0
  · have hc' : (((Finset.range N).filter (fun j => j < k ∧ N - 1 - j < l)).card : ℝ) ≤ k + l - N := by
      have e1 : (((Finset.range N).filter (fun j => j < k ∧ N - 1 - j < l)).card : ℝ) ≤
          ((k - (N - l) : ℕ) : ℝ) := by exact_mod_cast hc
      have e2 : ((k - (N - l) : ℕ) : ℝ) + N = k + l := by exact_mod_cast h
      linarith
    have e : av N k - bv N l = ((k : ℝ) + l - N) / N := by
      unfold av bv; field_simp; ring
    calc _ ≤ ((k : ℝ) + l - N) / N := div_le_div_of_nonneg_right hc' hNr.le
      _ = av N k - bv N l := e.symm
      _ ≤ _ := h1

lemma fb_ge2 (hN : 0 < N) (hz1 : z < 1) :
    (∑ j ∈ Finset.range N, Tt N z (j + 1) * Tt N z (N - j)) / N ≤ firstBestGFT (mkt N z) := by
  unfold firstBestGFT
  rw [typeM hz1, integral_dsum _ _ (w2_nonneg hz1)]
  have hT : ∀ j ∈ Finset.range N, Tt N z (j + 1) * Tt N z (N - j) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        if j < p.1 ∧ N - 1 - j < p.2 then wt N z p.1 * wt N z p.2 else 0 := by
    intro j hj
    have hj' : j < N := Finset.mem_range.1 hj
    rw [← tail_wt j (by omega), show N - j = (N - 1 - j) + 1 by omega, ← tail_wt (N - 1 - j) (by omega),
      Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h1 : j < k <;> by_cases h2 : N - 1 - j < l <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hT, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpl : p.2 ≤ N := by
    have := (Finset.mem_product.1 hp).2; rw [Finset.mem_range] at this; omega
  have := cnt_le (z := z) hN (k := p.1) (l := p.2) hpl
  calc _ = wt N z p.1 * wt N z p.2 *
        ((((Finset.range N).filter (fun j => j < p.1 ∧ N - 1 - j < p.2)).card : ℝ) / N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (w2_nonneg hz1 p)

lemma S_pos (hN : 0 < N) (hz1 : z < 1) : 0 < ∑ j ∈ Finset.range N, Tt N z (j + 1) * Tt N z (N - j) := by
  refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.2 hN⟩
  have hj' : j < N := Finset.mem_range.1 hj
  rw [Tt_of_le (by omega), Tt_of_le (by omega)]
  positivity

lemma fb_pos (hN : 0 < N) (hz1 : z < 1) : 0 < firstBestGFT (mkt N z) :=
  lt_of_lt_of_le (div_pos (S_pos hN hz1) (by exact_mod_cast hN)) (fb_ge2 hN hz1)

end fb2

lemma Tt_eq_hf {z : ℝ} (n j : ℕ) (hj : j < 2 * n + 1) :
    Tt (2 * n + 1) z (j + 1) * Tt (2 * n + 1) z (2 * n + 1 - j) =
      hf (2 * (n : ℝ) + 4) z ((j : ℝ) + 2) := by
  have hjr : (j : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : j ≤ 2 * n)
  rw [Tt_of_le (by omega), Tt_of_le (by omega), hf_split (by positivity) (by linarith)]
  have e : (((2 * n + 1 - j : ℕ)) : ℝ) + 1 = 2 * (n : ℝ) + 4 - ((j : ℝ) + 2) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; push_cast; ring_nf

lemma betaFn_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < betaFn z z := by
  have h2 := hf_iiL (z := z) hz0 (le_refl (4 : ℝ))
  norm_num at h2
  have hii : IntervalIntegrable (hf 4 z) volume 0 4 := (hf_ii02 hz0 (le_refl _)).trans h2
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hii
    (fun x hx => Real.rpow_pos_of_pos (mul_pos hx.1 (by linarith [hx.2])) _) (by norm_num)
  rw [hf_total (by norm_num)] at hpos
  by_contra h
  push Not at h
  have : 4 * ((4:ℝ) ^ (z - 1) * (4:ℝ) ^ (z - 1)) * betaFn z z ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  linarith

end SecondBestMatch.L55Aux

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.L55Aux

lemma fin_arith {a g ε B P cY T S N u : ℝ} (hN : 0 < N) (hgε : 0 < g + ε) (hgB : g * B = a)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hw : T * N ≤ P * (1 + u)) (hu : a * u ≤ ε * B / 2)
    (hcY : (g + ε) * cY ≤ ε * B / 2 * P) (hS : P * B - cY ≤ S) : a * T ≤ (g + ε) * (S / N) := by
  have h1 : a * (T * N) ≤ a * (P * (1 + u)) := mul_le_mul_of_nonneg_left hw ha
  have h2 : a * u * P ≤ ε * B / 2 * P := mul_le_mul_of_nonneg_right hu hP
  have h3 : (g + ε) * (P * B - cY) ≤ (g + ε) * S := mul_le_mul_of_nonneg_left hS hgε.le
  have key : a * T * N ≤ (g + ε) * S := by
    have e : (g + ε) * (P * B - cY) = g * B * P + ε * B * P - (g + ε) * cY := by ring
    rw [hgB] at e
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hN]
  linarith

lemma exists_n (z K A : ℝ) (hz0 : 0 < z) : ∃ n : ℕ, K ≤ ((n : ℝ) + 2) ^ z ∧ A ≤ (n : ℝ) + 1 := by
  refine ⟨⌈max ((max K 1) ^ z⁻¹) A⌉₊, ?_, ?_⟩
  · have hn := (le_max_left _ _).trans (Nat.le_ceil (max ((max K 1) ^ z⁻¹) A))
    have h1 : ((max K 1) ^ z⁻¹) ^ z ≤ ((⌈max ((max K 1) ^ z⁻¹) A⌉₊ : ℕ) : ℝ) ^ z :=
      Real.rpow_le_rpow (by positivity) hn hz0.le
    rw [Real.rpow_inv_rpow (by positivity) hz0.ne'] at h1
    have h2 : ((⌈max ((max K 1) ^ z⁻¹) A⌉₊ : ℕ) : ℝ) ^ z ≤
        ((⌈max ((max K 1) ^ z⁻¹) A⌉₊ : ℕ) + 2 : ℝ) ^ z :=
      Real.rpow_le_rpow (by positivity) (by linarith) hz0.le
    linarith [le_max_left K 1]
  · have := (le_max_right _ _).trans (Nat.le_ceil (max ((max K 1) ^ z⁻¹) A))
    linarith

lemma wN_bound {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) :
    wt (2 * n + 1) z (2 * n + 1) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ≤
      (2 * (n:ℝ) + 4) * ((2 * (n:ℝ) + 4) ^ (z - 1) * (2 * (n:ℝ) + 4) ^ (z - 1)) *
        (1 + 1 / ((n:ℝ) + 1)) := by
  have hL : (0:ℝ) < 2 * (n:ℝ) + 4 := by positivity
  have hw : wt (2 * n + 1) z (2 * n + 1) = (2 * (n:ℝ) + 2) ^ (z - 1) := by
    unfold wt
    rw [Tt_of_le le_rfl, Tt_of_gt (by omega : 2 * n + 1 < 2 * n + 1 + 1), sub_zero]
    push_cast; ring_nf
  have hwle : (2 * (n:ℝ) + 2) ^ (z - 1) ≤
      (2 * (n:ℝ) + 4) ^ (z - 1) * ((2 * (n:ℝ) + 4) / (2 * (n:ℝ) + 2)) := by
    rw [Real.rpow_sub_one (by positivity), Real.rpow_sub_one hL.ne']
    have h1 : (2 * (n:ℝ) + 2) ^ z ≤ (2 * (n:ℝ) + 4) ^ z :=
      Real.rpow_le_rpow (by positivity) (by linarith) hz0.le
    calc (2 * (n:ℝ) + 2) ^ z / (2 * (n:ℝ) + 2) ≤ (2 * (n:ℝ) + 4) ^ z / (2 * (n:ℝ) + 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = _ := by field_simp
  rw [hw]
  set A := (2 * (n:ℝ) + 4) ^ (z - 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : ((2 * (n:ℝ) + 2) ^ (z - 1)) ^ 2 ≤ (A * ((2 * (n:ℝ) + 4) / (2 * (n:ℝ) + 2))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hwle 2
  have hratio : ((2 * (n:ℝ) + 4) / (2 * (n:ℝ) + 2)) ^ 2 * (2 * (n:ℝ) + 1) ≤
      (2 * (n:ℝ) + 4) * (1 + 1 / ((n:ℝ) + 1)) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e : (2 * (n:ℝ) + 4) * (1 + 1 / ((n:ℝ) + 1)) * (2 * (n:ℝ) + 2) ^ 2 =
        (2 * (n:ℝ) + 4) * ((n:ℝ) + 2) * 4 * ((n:ℝ) + 1) := by field_simp; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (2 * (n:ℝ) + 4)) (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
  push_cast
  calc ((2 * (n:ℝ) + 2) ^ (z - 1)) ^ 2 * (2 * (n:ℝ) + 1)
      ≤ (A * ((2 * (n:ℝ) + 4) / (2 * (n:ℝ) + 2))) ^ 2 * (2 * (n:ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = A ^ 2 * (((2 * (n:ℝ) + 4) / (2 * (n:ℝ) + 2)) ^ 2 * (2 * (n:ℝ) + 1)) := by ring
    _ ≤ A ^ 2 * ((2 * (n:ℝ) + 4) * (1 + 1 / ((n:ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

lemma P_eq {z : ℝ} (n : ℕ) :
    (2 * (n:ℝ) + 4) * ((2 * (n:ℝ) + 4) ^ (z - 1) * (2 * (n:ℝ) + 4) ^ (z - 1)) =
      (2 * ((2:ℝ) ^ (z - 1) * (2:ℝ) ^ (z - 1))) * ((n:ℝ) + 2) ^ z * ((n:ℝ) + 2) ^ (z - 1) := by
  have hLz : (2 * (n:ℝ) + 4) ^ (z - 1) = (2:ℝ) ^ (z - 1) * ((n:ℝ) + 2) ^ (z - 1) := by
    rw [show 2 * (n:ℝ) + 4 = 2 * ((n:ℝ) + 2) by ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  have hX : ((n:ℝ) + 2) ^ z = ((n:ℝ) + 2) * ((n:ℝ) + 2) ^ (z - 1) := by
    rw [Real.rpow_sub_one (by positivity)]; field_simp
  rw [hLz, hX]; ring

lemma S_lower {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (n : ℕ) :
    (2 * (n:ℝ) + 4) * ((2 * (n:ℝ) + 4) ^ (z - 1) * (2 * (n:ℝ) + 4) ^ (z - 1)) * betaFn z z -
        (2 * (2 ^ z / z)) * ((n:ℝ) + 2) ^ (z - 1) ≤
      ∑ j ∈ Finset.range (2 * n + 1), Tt (2 * n + 1) z (j + 1) * Tt (2 * n + 1) z (2 * n + 1 - j) := by
  rw [Finset.sum_congr rfl fun j hj => Tt_eq_hf n j (Finset.mem_range.1 hj)]
  have := riemann (L := 2 * (n:ℝ) + 4) hz0 hz1 n rfl
  linarith

theorem clause2_pos (α : ℝ) (hα : 0 < α) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : Market (Fin 1) (Fin 1),
      m.edges = {(0, 0)} ∧ m.family = {∅, {(0, 0)}} ∧ IsUnitMarket m ∧
        IsFiniteSupportMarket m ∧ 0 < firstBestGFT m ∧
        ∀ q, InPolytope m q → ordGFT m q + α * virtGFT m q ≤ (gCoeff α + ε) * firstBestGFT m := by
  have hz0 : (0:ℝ) < 1 / (1 + α) := by positivity
  have hz1 : 1 / (1 + α) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hαz : (1 - 1 / (1 + α)) / (1 / (1 + α)) = α := by field_simp; ring
  have hB := betaFn_pos hz0 hz1
  have hg : gCoeff α = (1 + α) / betaFn (1 / (1 + α)) (1 / (1 + α)) := rfl
  rw [hg]
  generalize hz : 1 / (1 + α) = z at hz0 hz1 hαz hB
  generalize hBd : betaFn z z = B at hB
  have hgB : (1 + α) / B * B = 1 + α := div_mul_cancel₀ _ hB.ne'
  have hgε : 0 < (1 + α) / B + ε := by positivity
  have hD : 0 < 2 * ((2:ℝ) ^ (z - 1) * (2:ℝ) ^ (z - 1)) := by positivity
  have hc : 0 < 2 * (2 ^ z / z) := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_n z
    (2 * ((1 + α) / B + ε) * (2 * (2 ^ z / z)) / (ε * B * (2 * ((2:ℝ) ^ (z - 1) * (2:ℝ) ^ (z - 1)))))
    (2 * (1 + α) / (ε * B)) hz0
  have hN : 0 < 2 * n + 1 := by omega
  have hFB := fb_pos (z := z) hN hz1
  refine ⟨mkt (2 * n + 1) z, rfl, rfl, unit_mkt hN hz1, fin_mkt, hFB, fun q hq => ?_⟩
  have hlag := lag_le hN hz0 hz1 q hq
  rw [hαz] at hlag
  have hfb := fb_ge2 hN hz1
  have hS := S_lower hz0 hz1 n
  rw [hBd, P_eq] at hS
  have hw := wN_bound hz0 hz1 n
  rw [P_eq] at hw
  have hY : 0 < ((n:ℝ) + 2) ^ (z - 1) := by positivity
  have hu : (1 + α) * (1 / ((n:ℝ) + 1)) ≤ ε * B / 2 := by
    rw [div_le_iff₀ (by positivity)] at hn2
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε hB]
  have hcY : ((1 + α) / B + ε) * ((2 * (2 ^ z / z)) * ((n:ℝ) + 2) ^ (z - 1)) ≤
      ε * B / 2 * ((2 * ((2:ℝ) ^ (z - 1) * (2:ℝ) ^ (z - 1))) * ((n:ℝ) + 2) ^ z *
        ((n:ℝ) + 2) ^ (z - 1)) := by
    rw [div_le_iff₀ (by positivity)] at hn1
    have := mul_le_mul_of_nonneg_right hn1 hY.le
    nlinarith
  have key := fin_arith (by exact_mod_cast hN : (0:ℝ) < ((2 * n + 1 : ℕ) : ℝ)) hgε hgB (by linarith)
    (by positivity) hw hu hcY hS
  calc _ ≤ (1 + α) * wt (2 * n + 1) z (2 * n + 1) ^ 2 := hlag
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul_of_nonneg_left hfb hgε.le

theorem clause2_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ m : Market (Fin 1) (Fin 1),
      m.edges = {(0, 0)} ∧ m.family = {∅, {(0, 0)}} ∧ IsUnitMarket m ∧
        IsFiniteSupportMarket m ∧ 0 < firstBestGFT m ∧
        ∀ q, InPolytope m q → ordGFT m q + 0 * virtGFT m q ≤ (gCoeff 0 + ε) * firstBestGFT m := by
  have hU := unit_mkt (N := 1) (z := 1 / 2) one_pos (by norm_num)
  have h0 := fb_pos (N := 1) (z := 1 / 2) one_pos (by norm_num)
  refine ⟨mkt 1 (1 / 2), rfl, rfl, hU, fin_mkt, h0, fun q hq => ?_⟩
  rw [gCoeff_zero, zero_mul, add_zero]
  have := ord_le_fb _ hU fin_mkt q hq
  nlinarith

end SecondBestMatch.L55Aux

open SecondBestMatch MatchingGFT.TightE in
theorem solution (α : ℝ) (hα : 0 ≤ α) :
    (∀ (B S : Type) [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S),
      IsUnitMarket m → IsFiniteSupportMarket m → 0 < firstBestGFT m →
        ∃ q, InPolytope m q ∧ gCoeff α * firstBestGFT m ≤ ordGFT m q + α * virtGFT m q) ∧
    (∀ ε : ℝ, 0 < ε → ∃ m : Market (Fin 1) (Fin 1),
      m.edges = {(0, 0)} ∧ m.family = {∅, {(0, 0)}} ∧ IsUnitMarket m ∧
        IsFiniteSupportMarket m ∧ 0 < firstBestGFT m ∧
        ∀ q, InPolytope m q → ordGFT m q + α * virtGFT m q ≤ (gCoeff α + ε) * firstBestGFT m) := by
  refine ⟨fun B S _ _ _ _ m hm hfs hpos => SecondBestMatch.L55Aux.clause1 α hα m hm hfs hpos,
    fun ε hε => ?_⟩
  rcases eq_or_lt_of_le hα with rfl | h
  · exact SecondBestMatch.L55Aux.clause2_zero ε hε
  · exact SecondBestMatch.L55Aux.clause2_pos α h ε hε
