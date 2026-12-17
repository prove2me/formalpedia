-- Prove2me | solution 1 for EqTransfers.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:59:24.508992+00:00
-- url     : https://prove2.me/submissions/486431a7-da30-4ef2-a6df-87d2674231fe

import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA
import Theorems.hex_ad.hex_d2.Thm_EqTransfers_lemma_5_1
import Theorems.hex_fc.hex_32.Thm_EqTransfers_lemma_5_3
import Theorems.hex_51.hex_58.Thm_EqTransfers_lemma_5_7
import Theorems.hex_f7.hex_42.Thm_EqTransfers_lemma_5_9
import Theorems.hex_e9.hex_1b.Thm_EqTransfers_lemma_B_2
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem uniform_ok (α : Type*) [Fintype α] [Nonempty α] :
    AGT.IsLottery (uniformLottery α) := by
  constructor
  · intro a; dsimp [uniformLottery]; positivity
  · simp [uniformLottery, nsmul_eq_mul, Fintype.card_ne_zero]

private theorem proj_spec {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    AGT.IsLottery (projSimplex v) ∧ ∀ z, AGT.IsLottery z →
      ∑ a, (projSimplex v a - v a)^2 ≤ ∑ a, (z a - v a)^2 := by
  apply Classical.epsilon_spec (p := fun y : α → ℝ => AGT.IsLottery y ∧ ∀ z, AGT.IsLottery z → ∑ a, (y a-v a)^2 ≤ ∑ a, (z a-v a)^2)
  obtain ⟨z,hz,hm⟩ := (isCompact_stdSimplex ℝ α).exists_isMinOn
    ⟨uniformLottery α, uniform_ok α⟩ (f := fun z => ∑ a, (z a - v a)^2) (by fun_prop)
  exact ⟨z,hz,fun w hw => hm hw⟩

private theorem proj_first {α : Type*} [Fintype α] [Nonempty α] (v z : α → ℝ)
    (hz : AGT.IsLottery z) :
    ∑ a, (v a - projSimplex v a) * (z a - projSimplex v a) ≤ 0 := by
  classical
  let y := projSimplex v
  let L := ∑ a, (v a - y a) * (z a - y a)
  let Q := ∑ a, (z a - y a)^2
  change L ≤ 0
  by_contra! hL
  have hQ : 0 ≤ Q := sum_nonneg fun a _ => sq_nonneg _
  let t := min 1 (L / (Q+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hL (by positivity))
  have ht1 : t ≤ 1 := min_le_left .. 
  have htQ : t * (Q+1) ≤ L := (le_div_iff₀ (by positivity : 0 < Q+1)).mp (min_le_right ..)
  have hz' : (1-t) • y + t • z ∈ stdSimplex ℝ α :=
    convex_stdSimplex ℝ α (proj_spec v).1 hz (sub_nonneg.mpr ht1) ht.le (by ring)
  have hm := (proj_spec v).2 _ hz'
  have he : ∑ a, (((1-t) • y + t • z) a - v a)^2 =
      (∑ a, (y a - v a)^2) - (2*t)*L + t^2*Q := by
    simp only [L, Q, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl; intro a _; ring
  rw [he] at hm
  change (∑ a, (y a - v a)^2) ≤ _ at hm
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htQ), mul_pos ht hL]

private theorem mass_one (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) :
    ∑ a, AGT.profileProb π a = 1 := by
  change (∑ s : ∀ j,S j, ∏ j, π j (s j)) = 1
  rw [← Fintype.prod_sum]
  simp_rw [fun j => (hπ j).2, prod_const_one]

private theorem bounds (u : Fin N → (∀ i, S i) → ℝ) (hu : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (i : Fin N) :
    0 ≤ AGT.expectedPayoff u π i ∧ AGT.expectedPayoff u π i ≤ 1 := by
  have hw (s : ∀ j,S j) : 0 ≤ AGT.profileProb π s := prod_nonneg fun j _ => (hπ j).1 _
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (hw s) (hu i s).1
  · rw [← mass_one π hπ]
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (hw s) (hu i s).2

private theorem nonnegTransfer (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (hπ : AGT.IsMixedProfile π) : IsPaymentPlan (transferPayment u π) := by
  classical
  intro k i _
  let w := fun a : ∀ j, S j => (∏ j ∈ univ.erase i, π j (a j)) * u k a
  have factor (s : S i → ℝ) :
      AGT.expectedPayoff u (Function.update π i s) k = ∑ a, s (a i) * w a := by
    apply sum_congr rfl; intro a _
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc]
    congr 2
    apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have he : AGT.expectedPayoff u π k =
      ∑ c, π i c * AGT.expectedPayoff u (unilDev π i c) k := by
    have h0 := factor (π i)
    simp only [Function.update_eq_self] at h0
    rw [h0]
    simp_rw [unilDev, factor, mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro a _
    simp [pureLottery, mul_ite, ite_mul, eq_comm]
  apply sub_nonneg.mpr
  calc
    pairDevMin u π k i = ∑ c, π i c * pairDevMin u π k i := by rw [← sum_mul, (hπ i).2, one_mul]
    _ ≤ _ := he ▸ sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ c)) ((hπ i).1 c)

private theorem iter_ok (u : Fin N → (∀ i, S i) → ℝ) (η : ℝ) (n : ℕ) :
    AGT.IsMixedProfile (pgaIter u η n) := by
  cases n with
  | zero => exact fun i => uniform_ok _
  | succ n => cases n with
    | zero => exact fun i => uniform_ok _
    | succ n => exact fun i => (proj_spec _).1

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (T : ℕ) (hT : 1 ≤ T) (η : ℝ) (hη0 : 0 < η)
    (hη : η ≤ 1 / (2 * (N : ℝ) * (maxActions S : ℝ))) :
    ∃ t ∈ Finset.Icc 1 T,
      Compatibility u (pgaIter u η t) (transferPayment u (pgaIter u η t)) ∧
      ∀ i (c : S i),
        AGT.expectedPayoff u (unilDev (pgaIter u η t) i c) i -
            (AGT.expectedPayoff u (pgaIter u η t) i +
              ∑ j ∈ univ.erase i, transferPayment u (pgaIter u η t) j i) ≤
          3 * Real.sqrt (2 * (N : ℝ) / (η * (T : ℝ))) := by
  classical
  let π := fun n => pgaIter u η (n+1)
  let W := fun n => socialWelfare u (π n)
  have hπ (n : ℕ) : AGT.IsMixedProfile (π n) := iter_ok u η (n+1) 
  have hW0 : 0 ≤ W 0 := sum_nonneg fun i _ => (bounds u hP.2.2.2 _ (hπ 0) i).1
  have hWT : W T ≤ N := by
    calc
      _ ≤ ∑ i : Fin N, (1 : ℝ) := sum_le_sum fun i _ => (bounds u hP.2.2.2 _ (hπ T) i).2
      _ = _ := by simp
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨n, hn, hstep⟩ : ∃ n ∈ range T, W (n+1) - W n ≤ N / T := by
    by_contra! hn
    have hsum := sum_lt_sum_of_nonempty (show (range T).Nonempty from ⟨0, mem_range.mpr (by omega)⟩) hn
    rw [sum_range_sub] at hsum
    simp [nsmul_eq_mul, ne_of_gt hT0] at hsum
    rw [mul_div_cancel₀ _ (ne_of_gt hT0)] at hsum
    linarith
  have hn0 : 0 < (N : ℝ) * maxActions S := by
    by_contra! hz
    have he : (N : ℝ) * maxActions S = 0 := le_antisymm hz (by positivity)
    rw [mul_assoc, he] at hη; norm_num at hη; linarith
  have hscale : η * (2 * ((N : ℝ) * maxActions S)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by simpa [mul_assoc] using hη)
  let x := π n
  let y := π (n+1)
  let g := gradSW u x
  let D := ∑ i, blockSqNorm (y i - x i)
  have hD : 0 ≤ D := sum_nonneg fun i _ => sum_nonneg fun a _ => sq_nonneg _
  have hform (i : Fin N) : y i = projSimplex (fun a => x i a + η * g i a) := by
    change projSimplex _ = _
    congr 1; funext a
    simp [g, lemma_B_2 u x (hπ n), payoffVector]; rfl
  have hyproj : IsProfileProj y (x + η • g) := by
    refine ⟨hπ _, fun z hz => sum_le_sum fun i _ => ?_⟩
    change ∑ a, (y i a - (x i a + η * g i a))^2 ≤ ∑ a, (z i a - (x i a + η * g i a))^2
    rw [hform]
    exact (proj_spec _).2 _ (hz i)
  have hdot : D ≤ η * pInner g (y-x) := by
    dsimp only [D, pInner]
    rw [mul_sum]
    apply sum_le_sum; intro i _
    have hv := proj_first (fun a => x i a + η*g i a) (x i) (hπ n i)
    rw [← hform] at hv
    rw [blockSqNorm, mul_sum, ← sub_nonpos, ← sum_sub_distrib]
    refine le_trans (le_of_eq ?_) hv
    apply sum_congr rfl; intro a _; simp; ring
  have hsm := (lemma_5_7 u nbr V hP x y (hπ _) (hπ _)).2
  change |W (n+1) - W n - pInner g (y-x)| ≤ ((N : ℝ)*maxActions S)*D at hsm
  have hm := (abs_le.mp hsm).1
  have hdn : D ≤ 2 * η * (N / T) := by
    nlinarith [mul_nonneg hη0.le (sub_nonneg.mpr hm), mul_nonneg hD (sub_nonneg.mpr hscale),
      mul_nonneg hη0.le (sub_nonneg.mpr hstep)]
  refine ⟨n+1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hn; omega⟩, ?_, ?_⟩
  · exact (lemma_5_1 u nbr V hP x (hπ _) _ (nonnegTransfer u x (hπ _))).2 fun _ _ _ => le_rfl
  intro i c
  letI : Nonempty (Σ k, S k) := ⟨⟨i,c⟩⟩
  apply (lemma_5_9 u η hη0 (n+1) (by omega) i c).trans
  apply ciSup_le; intro a
  have hη' : η ≤ 1 / ((N : ℝ) * maxActions S) := (le_div_iff₀ hn0).mpr (by nlinarith [mul_pos hη0 hn0])
  apply (lemma_5_3 u hP.2.2.2 x (hπ _) η hη0 hη' y hyproj a.1 a.2).trans
  change 3 / η * Real.sqrt D ≤ _
  have he : D ≤ η^2 * (2 * N / (η * T)) := by
    convert hdn using 1 <;> field_simp <;> ring
  have hsq := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0.le] at hsq
  calc
    _ ≤ 3 / η * (η * Real.sqrt (2 * N / (η * T))) := by gcongr
    _ = _ := by field_simp
