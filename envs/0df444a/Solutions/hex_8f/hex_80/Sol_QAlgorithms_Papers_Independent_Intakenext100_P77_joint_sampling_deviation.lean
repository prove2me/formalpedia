-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P77.joint_sampling_deviation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:45:37.358118+00:00
-- url     : https://prove2.me/submissions/669b1827-6178-4a8f-9f40-ce082f9961c9

import Definitions.hex_fa.hex_d2.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P77
open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)
open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace H24

theorem exists_perm {N : ℕ} (s t : Finset (Fin N)) (h : s.card = t.card) :
    ∃ τ : Equiv.Perm (Fin N), s.map τ.toEmbedding = t := by
  have e : {x // x ∈ s} ≃ {x // x ∈ t} := Fintype.equivOfCardEq (by simp [h])
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact Equiv.extendSubtype_mem e a ha
  · rw [Finset.card_map, h]

def actB {n : ℕ} (s0 : Finset (Fin (n + n))) (h0 : s0.card = n)
    (σ : Equiv.Perm (Fin (n + n))) : BalancedPartition n :=
  ⟨s0.map σ.toEmbedding, by rw [Finset.card_map, h0]⟩

theorem fiber_sum {n : ℕ} (G : BalancedPartition n → ℝ) (s0 : Finset (Fin (n + n)))
    (h0 : s0.card = n) :
    ∑ σ : Equiv.Perm (Fin (n + n)), G (actB s0 h0 σ)
      = ∑ s : BalancedPartition n,
        ((Finset.univ.filter fun σ => actB s0 h0 σ = s).card : ℝ) * G s := by
  rw [← Finset.sum_fiberwise Finset.univ (actB s0 h0) (fun σ => G (actB s0 h0 σ))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G s)
    (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
  rw [Finset.sum_const, nsmul_eq_mul]

theorem fiber_card {n : ℕ} (s0 : Finset (Fin (n + n))) (h0 : s0.card = n)
    (s s' : BalancedPartition n) :
    (Finset.univ.filter fun σ => actB s0 h0 σ = s).card =
      (Finset.univ.filter fun σ => actB s0 h0 σ = s').card := by
  obtain ⟨τ, hτ⟩ := exists_perm s.val s'.val (by rw [s.2, s'.2])
  refine Finset.card_equiv (Equiv.mulLeft τ) fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
  have hm : (actB s0 h0 (τ * σ)).val = (actB s0 h0 σ).val.map τ.toEmbedding := by
    show s0.map (τ * σ).toEmbedding = (s0.map σ.toEmbedding).map τ.toEmbedding
    rw [Finset.map_map]; rfl
  constructor
  · intro h
    apply Subtype.ext
    rw [hm, h, hτ]
  · intro h
    apply Subtype.ext
    have := congrArg Subtype.val h
    rw [hm, ← hτ] at this
    exact Finset.map_injective _ this

theorem perm_avg {n : ℕ} (G : BalancedPartition n → ℝ) (s0 : Finset (Fin (n + n)))
    (h0 : s0.card = n) :
    (Fintype.card (BalancedPartition n) : ℝ) * ∑ σ : Equiv.Perm (Fin (n + n)), G (actB s0 h0 σ)
      = (Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ) * ∑ s : BalancedPartition n, G s := by
  set s1 : BalancedPartition n := ⟨s0, h0⟩
  set h : ℝ := ((Finset.univ.filter fun σ => actB s0 h0 σ = s1).card : ℝ) with hh
  have hc : ∀ s : BalancedPartition n,
      ((Finset.univ.filter fun σ => actB s0 h0 σ = s).card : ℝ) = h := by
    intro s; rw [hh, fiber_card s0 h0 s s1]
  have e1 := fiber_sum G s0 h0
  have e2 := fiber_sum (fun _ => 1) s0 h0
  simp only [hc, ← Finset.mul_sum] at e1 e2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at e2
  rw [e1, e2]; ring

def pos {n : ℕ} (b : Fin n → Bool) (k : Fin n) : Fin (n + n) :=
  if b k then Fin.natAdd n k else Fin.castAdd n k

theorem pos_inj {n : ℕ} (b : Fin n → Bool) : Function.Injective (pos b) := by
  intro k k' h
  have := congrArg Fin.val h
  unfold pos at this
  ext
  split_ifs at this <;> simp at this <;> omega

def sb {n : ℕ} (b : Fin n → Bool) : Finset (Fin (n + n)) := Finset.univ.image (pos b)

theorem sb_card {n : ℕ} (b : Fin n → Bool) : (sb b).card = n := by
  unfold sb
  rw [Finset.card_image_of_injective _ (pos_inj b)]; simp

def Dfun {n : ℕ} (f : Fin (n + n) → ℝ) (s : Finset (Fin (n + n))) : ℝ :=
  ∑ q ∈ s, f q - ∑ q ∈ Finset.univ \ s, f q

def sg (x : Bool) : ℝ := if x then 1 else -1

theorem Dfun_pair {n : ℕ} (f : Fin (n + n) → ℝ) (σ : Equiv.Perm (Fin (n + n)))
    (b : Fin n → Bool) :
    Dfun f ((sb b).map σ.toEmbedding) =
      ∑ k : Fin n, sg (b k) * (f (σ (Fin.natAdd n k)) - f (σ (Fin.castAdd n k))) := by
  have h1 : ∑ q ∈ Finset.univ \ ((sb b).map σ.toEmbedding), f q =
      ∑ q, f q - ∑ q ∈ (sb b).map σ.toEmbedding, f q := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ((sb b).map σ.toEmbedding))]; ring
  have h2 : ∑ q ∈ (sb b).map σ.toEmbedding, f q = ∑ k : Fin n, f (σ (pos b k)) := by
    rw [Finset.sum_map]
    unfold sb
    rw [Finset.sum_image (fun x _ y _ h => pos_inj b h)]
    rfl
  have h3 : ∑ q, f q = ∑ k : Fin n, f (σ (Fin.castAdd n k)) + ∑ k : Fin n, f (σ (Fin.natAdd n k)) := by
    rw [← Equiv.sum_comp σ f, Fin.sum_univ_add]
  unfold Dfun
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  have : ∀ a b c : ℝ, a - (b - a) = 2 * a - b := fun a b c => by ring
  rw [this _ _ 0, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold pos sg
  cases b k <;> simp <;> ring

theorem coin_sum {n : ℕ} (lam : ℝ) (dd : Fin n → ℝ) (hd : ∀ k, dd k ^ 2 ≤ 1) :
    ∑ b : Fin n → Bool, Real.exp (lam * ∑ k, sg (b k) * dd k)
      ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * lam ^ 2 / 2) := by
  have e1 : ∀ b : Fin n → Bool, Real.exp (lam * ∑ k, sg (b k) * dd k)
      = ∏ k, Real.exp (lam * (sg (b k) * dd k)) := by
    intro b; rw [Finset.mul_sum, Real.exp_sum]
  simp only [e1]
  have e2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun k x => Real.exp (lam * (sg x * dd k)))
  rw [Fintype.piFinset_univ] at e2
  rw [← e2]
  have e3 : ∀ k : Fin n, ∑ x : Bool, Real.exp (lam * (sg x * dd k))
      ≤ 2 * Real.exp (lam ^ 2 / 2) := by
    intro k
    have hc := Real.cosh_le_exp_half_sq (lam * dd k)
    rw [Real.cosh_eq] at hc
    have hm : Real.exp ((lam * dd k) ^ 2 / 2) ≤ Real.exp (lam ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have : (lam * dd k) ^ 2 ≤ lam ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg lam, hd k]
      linarith
    simp only [Fintype.sum_bool, sg]
    simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, mul_neg]
    linarith
  calc ∏ k : Fin n, ∑ x : Bool, Real.exp (lam * (sg x * dd k))
      ≤ ∏ _k : Fin n, (2 * Real.exp (lam ^ 2 / 2)) :=
        Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun x _ => (Real.exp_pos _).le)
          (fun k _ => e3 k)
    _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * lam ^ 2 / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring

theorem mgf {n : ℕ} (f : Fin (n + n) → ℝ) (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (lam : ℝ) :
    ∑ s : BalancedPartition n, Real.exp (lam * Dfun f s.val)
      ≤ (Fintype.card (BalancedPartition n) : ℝ) * Real.exp ((n : ℝ) * lam ^ 2 / 2) := by
  set G : BalancedPartition n → ℝ := fun s => Real.exp (lam * Dfun f s.val) with hG
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have key : ∀ b : Fin n → Bool,
      (Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ) * ∑ s : BalancedPartition n, G s =
      (Fintype.card (BalancedPartition n) : ℝ) *
        ∑ σ : Equiv.Perm (Fin (n + n)), G (actB (sb b) (sb_card b) σ) :=
    fun b => (perm_avg G (sb b) (sb_card b)).symm
  have hsum : ∑ b : Fin n → Bool, ((Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ) *
      ∑ s : BalancedPartition n, G s) =
      (Fintype.card (BalancedPartition n) : ℝ) * ∑ σ : Equiv.Perm (Fin (n + n)),
        ∑ b : Fin n → Bool, G (actB (sb b) (sb_card b) σ) := by
    rw [Finset.sum_congr rfl fun b _ => key b, ← Finset.mul_sum, Finset.sum_comm]
  have hb : ∀ σ : Equiv.Perm (Fin (n + n)),
      ∑ b : Fin n → Bool, G (actB (sb b) (sb_card b) σ)
        ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * lam ^ 2 / 2) := by
    intro σ
    have : ∀ b : Fin n → Bool, G (actB (sb b) (sb_card b) σ) =
        Real.exp (lam * ∑ k : Fin n, sg (b k) *
          (f (σ (Fin.natAdd n k)) - f (σ (Fin.castAdd n k)))) := by
      intro b
      rw [← Dfun_pair]; rfl
    simp only [this]
    refine coin_sum lam _ fun k => ?_
    have a1 := hf (σ (Fin.natAdd n k))
    have a2 := hf (σ (Fin.castAdd n k))
    nlinarith [a1.1, a1.2, a2.1, a2.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hle : (Fintype.card (BalancedPartition n) : ℝ) * ∑ σ : Equiv.Perm (Fin (n + n)),
        ∑ b : Fin n → Bool, G (actB (sb b) (sb_card b) σ)
      ≤ (Fintype.card (BalancedPartition n) : ℝ) *
        ((Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ) *
          ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * lam ^ 2 / 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (n + n)), ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * lam ^ 2 / 2)) :=
          Finset.sum_le_sum fun σ _ => hb σ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum] at hle
  have hcb : ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    simp
  rw [hcb] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ) :=
    mul_pos h2 hN
  have : ((2 : ℝ) ^ n * (Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ)) *
      ∑ s : BalancedPartition n, G s ≤
      ((2 : ℝ) ^ n * (Fintype.card (Equiv.Perm (Fin (n + n))) : ℝ)) *
      ((Fintype.card (BalancedPartition n) : ℝ) * Real.exp ((n : ℝ) * lam ^ 2 / 2)) := by
    linarith
  exact le_of_mul_le_mul_left this hpos

theorem tail {n : ℕ} (c : Qubits (n + n)) (allowed margin : ℝ) (he : 0 < margin) :
    ∑ s : BalancedPartition n,
      (if (informationErrors s c : ℝ) ≥ n * (allowed + margin) ∧
        (testErrors s c : ℝ) ≤ n * allowed then (1 : ℝ) else 0)
      ≤ (Fintype.card (BalancedPartition n) : ℝ) * Real.exp (-(n : ℝ) * margin ^ 2 / 2) := by
  set f : Fin (n + n) → ℝ := fun q => if c q = true then 1 else 0 with hf
  have hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1 := by
    intro q; simp only [hf]; split_ifs <;> norm_num
  have hI : ∀ s : BalancedPartition n, (informationErrors s c : ℝ) = ∑ q ∈ s.val, f q := by
    intro s; unfold informationErrors; rw [Finset.natCast_card_filter]
  have hT : ∀ s : BalancedPartition n, (testErrors s c : ℝ) = ∑ q ∈ Finset.univ \ s.val, f q := by
    intro s; unfold testErrors; rw [Finset.natCast_card_filter]
  have hm := mgf f hf01 margin
  have step : ∀ s : BalancedPartition n,
      (if (informationErrors s c : ℝ) ≥ n * (allowed + margin) ∧
        (testErrors s c : ℝ) ≤ n * allowed then (1 : ℝ) else 0)
      ≤ Real.exp (-(n : ℝ) * margin ^ 2) * Real.exp (margin * Dfun f s.val) := by
    intro s
    rw [← Real.exp_add]
    split_ifs with h
    · rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hD : (n : ℝ) * margin ≤ Dfun f s.val := by
        unfold Dfun; rw [← hI, ← hT]; linarith [h.1, h.2]
      nlinarith [mul_le_mul_of_nonneg_left hD he.le]
    · exact (Real.exp_pos _).le
  calc _ ≤ ∑ s : BalancedPartition n,
        Real.exp (-(n : ℝ) * margin ^ 2) * Real.exp (margin * Dfun f s.val) :=
        Finset.sum_le_sum fun s _ => step s
    _ = Real.exp (-(n : ℝ) * margin ^ 2) *
        ∑ s : BalancedPartition n, Real.exp (margin * Dfun f s.val) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-(n : ℝ) * margin ^ 2) *
        ((Fintype.card (BalancedPartition n) : ℝ) * Real.exp ((n : ℝ) * margin ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end H24

theorem solution {n : ℕ} (hn : 1 ≤ n)
    (p : Law (Qubits (n + n))) (allowed margin : ℝ)
    (hp : 0 ≤ allowed) (hp1 : allowed ≤ 1) (he : 0 < margin) :
    samplingDeviation p allowed margin ≤ 2 * Real.exp (-(n : ℝ) * margin ^ 2 / 2) := by
  unfold samplingDeviation
  rw [Finset.sum_comm]
  have h1 : ∀ c : Qubits (n + n), ∑ s : BalancedPartition n,
      (if (informationErrors s c : ℝ) ≥ n * (allowed + margin) ∧
        (testErrors s c : ℝ) ≤ n * allowed then p.prob c else 0)
      ≤ p.prob c * ((Fintype.card (BalancedPartition n) : ℝ) *
        Real.exp (-(n : ℝ) * margin ^ 2 / 2)) := by
    intro c
    have := mul_le_mul_of_nonneg_left (H24.tail c allowed margin he) (p.nonneg c)
    rw [Finset.mul_sum] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have h2 : ∑ c : Qubits (n + n), ∑ s : BalancedPartition n,
      (if (informationErrors s c : ℝ) ≥ n * (allowed + margin) ∧
        (testErrors s c : ℝ) ≤ n * allowed then p.prob c else 0)
      ≤ (Fintype.card (BalancedPartition n) : ℝ) * Real.exp (-(n : ℝ) * margin ^ 2 / 2) := by
    refine le_trans (Finset.sum_le_sum fun c _ => h1 c) ?_
    rw [← Finset.sum_mul, p.total, one_mul]
  have hE : 0 < Real.exp (-(n : ℝ) * margin ^ 2 / 2) := Real.exp_pos _
  by_cases hB : (Fintype.card (BalancedPartition n) : ℝ) = 0
  · rw [hB, inv_zero, zero_mul]; linarith
  · have hBpos : 0 < (Fintype.card (BalancedPartition n) : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hB)
    calc _ ≤ (Fintype.card (BalancedPartition n) : ℝ)⁻¹ *
          ((Fintype.card (BalancedPartition n) : ℝ) * Real.exp (-(n : ℝ) * margin ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hBpos.le)
      _ = Real.exp (-(n : ℝ) * margin ^ 2 / 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hB, one_mul]
      _ ≤ _ := by linarith
