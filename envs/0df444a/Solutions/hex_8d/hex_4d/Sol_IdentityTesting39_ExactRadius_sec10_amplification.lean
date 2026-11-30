-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec10_amplification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:17.429794+00:00
-- url     : https://prove2.me/submissions/2d0d7a7d-09c6-438d-ab95-032629243f7c

import Definitions.hex_e4.hex_fa.Def_IdentityTesting39_ExactRadius_StatisticalModel

open scoped BigOperators
open IdentityTesting39.ExactRadius

namespace S10A

/-- The Chernoff-type tail of a Binomial(B,s) at B/2 for s ≤ 1/3. -/
lemma binom_tail (B : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1/3) :
    ∑ S : Finset (Fin B), (if B ≤ 2 * S.card then s ^ S.card * (1 - s) ^ (Sᶜ).card else 0)
      ≤ (17/18 : ℝ) ^ B := by
  have hterm : ∀ S : Finset (Fin B), (if B ≤ 2 * S.card then s ^ S.card * (1 - s) ^ (Sᶜ).card else 0)
      ≤ (2/3 : ℝ) ^ B * ((9/4 * s) ^ S.card * (1 - s) ^ (Sᶜ).card) := by
    intro S
    have hpos : 0 ≤ s ^ S.card * (1 - s) ^ (Sᶜ).card := by
      have : 0 ≤ 1 - s := by linarith
      positivity
    split_ifs with h
    · have h1 : (1 : ℝ) ≤ (2/3 : ℝ) ^ B * (9/4) ^ S.card := by
        have : (9/4 : ℝ) ^ S.card = (3/2) ^ (2 * S.card) := by rw [pow_mul]; norm_num
        rw [this]
        calc (1:ℝ) = (2/3) ^ B * (3/2) ^ B := by rw [← mul_pow]; norm_num
          _ ≤ _ := by gcongr; norm_num
      calc s ^ S.card * (1 - s) ^ (Sᶜ).card = 1 * (s ^ S.card * (1 - s) ^ (Sᶜ).card) := by ring
        _ ≤ ((2/3 : ℝ) ^ B * (9/4) ^ S.card) * (s ^ S.card * (1 - s) ^ (Sᶜ).card) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    · have : 0 ≤ 1 - s := by linarith
      positivity
  refine (Finset.sum_le_sum fun S _ => hterm S).trans ?_
  rw [← Finset.mul_sum]
  have hall : ∑ S : Finset (Fin B), (9/4 * s) ^ S.card * (1 - s) ^ (Sᶜ).card =
      (9/4 * s + (1 - s)) ^ B := by
    have := Finset.prod_add (fun _ : Fin B => 9/4 * s) (fun _ => 1 - s) Finset.univ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [this, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.compl_eq_univ_sdiff]
  rw [hall, ← mul_pow]
  gcongr
  · nlinarith
  · nlinarith

/-- The block of a long sample. -/
def blk {ι : Type*} {B m : ℕ} (b : Fin B) (y : Fin (B * m) → ι) : Fin m → ι :=
  fun j => y (finProdFinEquiv (b, j))

lemma sampleExpectation_blocks {ι : Type} [Fintype ι] (p : ι → ℝ) (B m : ℕ)
    (g : Fin B → (Fin m → ι) → ℝ) :
    sampleExpectation p (B * m) (fun y => ∏ b, g b (blk b y)) =
      ∏ b, sampleExpectation p m (g b) := by
  unfold sampleExpectation
  let e : (Fin B → Fin m → ι) ≃ (Fin (B * m) → ι) :=
    (Equiv.curry (Fin B) (Fin m) ι).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ι))
  have he : ∀ z b, blk b (e z) = z b := by
    intro z b; ext j; simp [e, blk, Equiv.arrowCongr]
  have hp : ∀ z, ∏ k, p (e z k) = ∏ b, ∏ j, p (z b j) := by
    intro z
    rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
    simp [e, Equiv.arrowCongr]; rfl
  rw [← e.sum_comp]
  simp_rw [he, hp, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]


lemma sum_prod_ite (B : ℕ) (a c : Fin B → ℝ) :
    ∑ S : Finset (Fin B), ∏ b, (if b ∈ S then a b else c b) = ∏ b, (a b + c b) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext b; simp
  · congr 1; ext b; simp

lemma prod_ite_const (B : ℕ) (S : Finset (Fin B)) (x y : ℝ) :
    ∏ b, (if b ∈ S then x else y) = x ^ S.card * y ^ (Sᶜ).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext b; simp
  · congr 1; ext b; simp

lemma sampleExpectation_one_sub {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ProbabilityVector p)
    (m : ℕ) (f : (Fin m → ι) → ℝ) :
    sampleExpectation p m (fun w => 1 - f w) = 1 - sampleExpectation p m f := by
  unfold sampleExpectation
  have h1 : ∑ x : Fin m → ι, ∏ j, p (x j) = 1 := by
    rw [← Fintype.sum_pow, hp.2, one_pow]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h1]

lemma sampleExpectation_sum {ι : Type} [Fintype ι] (p : ι → ℝ) (M : ℕ) {κ : Type} [Fintype κ]
    (c : κ → ℝ) (h : κ → (Fin M → ι) → ℝ) :
    sampleExpectation p M (fun y => ∑ k, c k * h k y) = ∑ k, c k * sampleExpectation p M (h k) := by
  unfold sampleExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring

end S10A

open S10A

theorem solution (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, 0 < B ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε : ℝ) (m : ℕ) (f : (Fin m → ι) → ℝ),
      ProbabilityVector q → AdmissibleTest q ε m f →
      ∃ F : (Fin (B*m) → ι) → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
        sampleExpectation q (B*m) F ≤ η ∧
        ∀ p, ProbabilityVector p → ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q →
          1 - η ≤ sampleExpectation p (B*m) F := by
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (17/18 : ℝ) < 1)
  set B := n0 + 1 with hB
  have hBη : (17/18 : ℝ) ^ B ≤ η :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn0.le
  refine ⟨B, by omega, ?_⟩
  intro ι _ q ε m f hq hf
  classical
  let g : Finset (Fin B) → Fin B → (Fin m → ι) → ℝ := fun S b w => if b ∈ S then f w else 1 - f w
  let c : Finset (Fin B) → ℝ := fun S => if B < 2 * S.card then 1 else 0
  let F : (Fin (B*m) → ι) → ℝ := fun y => ∑ S, c S * ∏ b, g S b (blk b y)
  have hf01 := hf.1
  have hg01 : ∀ S b w, g S b w ∈ Set.Icc (0:ℝ) 1 := by
    intro S b w; simp only [g]
    have := hf01 w
    split_ifs <;> constructor <;> linarith [this.1, this.2]
  refine ⟨F, ?_, ?_⟩
  · intro y
    constructor
    · exact Finset.sum_nonneg fun S _ => mul_nonneg (by simp only [c]; split_ifs <;> norm_num)
        (Finset.prod_nonneg fun b _ => (hg01 S b _).1)
    · calc F y ≤ ∑ S : Finset (Fin B), ∏ b, g S b (blk b y) :=
            Finset.sum_le_sum fun S _ => by
              have h0 : 0 ≤ ∏ b, g S b (blk b y) := Finset.prod_nonneg fun b _ => (hg01 S b _).1
              simp only [c]; split_ifs <;> nlinarith
        _ = ∏ b, (f (blk b y) + (1 - f (blk b y))) := by
            simp only [g]; exact sum_prod_ite B _ _
        _ = 1 := by simp
  -- expectation formula
  have hE : ∀ p, ProbabilityVector p → sampleExpectation p (B*m) F =
      ∑ S : Finset (Fin B), c S * ((sampleExpectation p m f) ^ S.card *
        (1 - sampleExpectation p m f) ^ (Sᶜ).card) := by
    intro p hp
    simp only [F]
    rw [sampleExpectation_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sampleExpectation_blocks, ← prod_ite_const]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [g]
    split_ifs
    · rfl
    · exact sampleExpectation_one_sub p hp m f
  have hnn : ∀ p, ProbabilityVector p → 0 ≤ sampleExpectation p m f := fun p hp =>
    Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => hp.1 _) (hf01 x).1
  have hle1 : ∀ p, ProbabilityVector p → sampleExpectation p m f ≤ 1 := by
    intro p hp
    have := sampleExpectation_one_sub p hp m f
    have h2 : 0 ≤ sampleExpectation p m (fun w => 1 - f w) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => hp.1 _)
        (by linarith [(hf01 x).2])
    linarith
  refine ⟨?_, ?_⟩
  · rw [hE q hq]
    set t := sampleExpectation q m f
    have ht : t ≤ 1/3 := hf.2.1
    refine le_trans ?_ (le_trans (binom_tail B t (hnn q hq) ht) hBη)
    refine Finset.sum_le_sum fun S _ => ?_
    have h0 : 0 ≤ t ^ S.card * (1 - t) ^ (Sᶜ).card := by
      have : 0 ≤ 1 - t := by linarith
      have := hnn q hq; positivity
    simp only [c]; split_ifs with h1 h2 h2 <;> first | omega | linarith
  · intro p hp hfar
    rw [hE p hp]
    set t := sampleExpectation p m f
    set u := 1 - t with hu
    have hu1 : u ≤ 1/3 := by
      have := hf.2.2 p hp hfar
      rw [sampleExpectation_one_sub p hp m f] at this; linarith
    have hu0 : 0 ≤ u := by linarith [hle1 p hp]
    have htot : ∑ S : Finset (Fin B), (1 - u) ^ S.card * u ^ (Sᶜ).card = 1 := by
      simp_rw [← prod_ite_const]
      rw [sum_prod_ite]; simp
    have hsplit : ∀ S : Finset (Fin B), (1 - u) ^ S.card * u ^ (Sᶜ).card =
        c S * ((1 - u) ^ S.card * u ^ (Sᶜ).card) +
        (if B < 2 * S.card then 0 else (1 - u) ^ S.card * u ^ (Sᶜ).card) := by
      intro S; simp only [c]; split_ifs <;> ring
    have hrest : ∑ S : Finset (Fin B), (if B < 2 * S.card then 0 else (1 - u) ^ S.card * u ^ (Sᶜ).card)
        = ∑ S : Finset (Fin B), (if B ≤ 2 * S.card then u ^ S.card * (1 - u) ^ (Sᶜ).card else 0) := by
      rw [← Equiv.sum_comp (compl_involutive.toPerm (fun S : Finset (Fin B) => Sᶜ))]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Function.Involutive.coe_toPerm, compl_compl]
      have hcard : S.card + (Sᶜ).card = B := by
        rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this; omega
      by_cases h : B < 2 * (Sᶜ).card
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]; ring
    have := binom_tail B u hu0 hu1
    have htt : t = 1 - u := by rw [hu]; ring
    rw [htt]
    rw [Finset.sum_congr rfl (fun S _ => hsplit S), Finset.sum_add_distrib] at htot
    rw [hrest] at htot
    linarith
