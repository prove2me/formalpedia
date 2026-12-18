-- Prove2me | solution 1 for EntAssistOneWay.Separation.Supplement.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:43:58.194513+00:00
-- url     : https://prove2.me/submissions/9b0743ac-5be8-4df0-82b0-32b56ba62d09

import Definitions.hex_ba.hex_d6.Def_EntAssistOneWay_Separation_Analysis
import Definitions.hex_4f.hex_e2.Def_EntAssistOneWay_Separation_Probability
import Definitions.hex_2d.hex_f2.Def_EntAssistOneWay_Separation_GroupProblems

open scoped BigOperators ComplexOrder
open Classical
open BooleanHiddenPartition.LowerBounds
open EntAssistOneWay.Separation
set_option autoImplicit false

namespace EntAssistOneWay.Separation.Supplement
end EntAssistOneWay.Separation.Supplement

open EntAssistOneWay.Separation.Supplement
noncomputable section

namespace T42

variable {G : Type} [CommGroup G] [Fintype G]

abbrev Ch (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

/-- evaluation of a character at a group element -/
def ev (χ : Ch G) (g : G) : ℂ := χ (Additive.ofMul g)

lemma ev_mul (χ : Ch G) (g h : G) : ev χ (g * h) = ev χ g * ev χ h := by
  unfold ev; rw [ofMul_mul, AddChar.map_add_eq_mul]

lemma ev_one (χ : Ch G) : ev χ 1 = 1 := by
  unfold ev; rw [ofMul_one, AddChar.map_zero_eq_one]

lemma norm_ev (χ : Ch G) (g : G) : ‖ev χ g‖ = 1 := AddChar.norm_apply χ _

/-- the annihilator condition -/
def Perp (H : Subgroup G) (χ : Ch G) : Prop := ∀ h ∈ H, ev χ h = 1

/-- orthogonality over all characters -/
lemma sum_ev (g : G) : ∑ χ : Ch G, ev χ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  unfold ev
  rw [AddChar.sum_apply_eq_ite]
  have : (Fintype.card (Additive G)) = Fintype.card G := Fintype.card_congr Additive.ofMul.symm
  rw [this]
  by_cases hg : g = 1
  · simp [hg]
  · rw [if_neg, if_neg hg]
    intro h; apply hg; simpa using h

/-- orthogonality over a subgroup -/
lemma sum_H (H : Subgroup G) (χ : Ch G) :
    ∑ h ∈ (H : Set G).toFinset, ev χ h = if Perp H χ then ((H : Set G).toFinset.card : ℂ) else 0 := by
  split_ifs with hp
  · rw [Finset.sum_congr rfl (fun h hh => hp h (by simpa using hh))]
    simp
  · unfold Perp at hp
    push Not at hp
    obtain ⟨h0, hh0, hne⟩ := hp
    set S := (H : Set G).toFinset with hS
    have hmul : ∑ h ∈ S, ev χ h = ev χ h0 * ∑ h ∈ S, ev χ h := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij' (fun h => h0 * h) (fun h => h0⁻¹ * h) ?_ ?_ ?_ ?_ ?_
      · intro h hh; simp only [hS, Set.mem_toFinset, SetLike.mem_coe] at hh ⊢
        exact H.mul_mem hh0 hh
      · intro h hh; simp only [hS, Set.mem_toFinset, SetLike.mem_coe] at hh ⊢
        exact H.mul_mem (H.inv_mem hh0) hh
      · intro h _; simp
      · intro h _; simp
      · intro h _; rw [ev_mul]
    have : (1 - ev χ h0) * ∑ h ∈ S, ev χ h = 0 := by
      rw [sub_mul, one_mul, ← hmul, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm hne
    · exact h1

lemma card_H_pos (H : Subgroup G) : (0 : ℂ) < ((H : Set G).toFinset.card : ℝ) := by
  have : 0 < (H : Set G).toFinset.card := Finset.card_pos.mpr ⟨1, by simp⟩
  exact_mod_cast this

/-- indicator of `Perp` -/
lemma ind_perp (H : Subgroup G) (χ : Ch G) :
    (if Perp H χ then (1 : ℂ) else 0) =
      ((H : Set G).toFinset.card : ℂ)⁻¹ * ∑ h ∈ (H : Set G).toFinset, ev χ h := by
  rw [sum_H]
  have hc : ((H : Set G).toFinset.card : ℂ) ≠ 0 := by
    have : 0 < (H : Set G).toFinset.card := Finset.card_pos.mpr ⟨1, by simp⟩
    exact_mod_cast this.ne'
  split_ifs
  · field_simp
  · simp

/-- the number of characters annihilating `H` -/
lemma count_perp (H : Subgroup G) :
    ∑ χ : Ch G, (if Perp H χ then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) / ((H : Set G).toFinset.card : ℂ) := by
  simp only [ind_perp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [sum_ev]
  rw [Finset.sum_ite_eq' (H : Set G).toFinset 1]
  simp [div_eq_inv_mul]

/-- the annihilator sum at an element outside `H` vanishes -/
lemma sum_perp_ev (H : Subgroup G) (g : G) (hg : g ∉ H) :
    ∑ χ : Ch G, (if Perp H χ then (1 : ℂ) else 0) * ev χ g = 0 := by
  simp only [ind_perp]
  have : ∀ χ : Ch G, ((H : Set G).toFinset.card : ℂ)⁻¹ * (∑ h ∈ (H : Set G).toFinset, ev χ h) * ev χ g =
      ((H : Set G).toFinset.card : ℂ)⁻¹ * ∑ h ∈ (H : Set G).toFinset, ev χ (h * g) := by
    intro χ; rw [mul_assoc, Finset.sum_mul]; simp only [ev_mul]
  simp only [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [sum_ev]
  have hz : ∀ h ∈ (H : Set G).toFinset, (if h * g = 1 then (Fintype.card G : ℂ) else 0) = 0 := by
    intro h hh
    rw [if_neg]
    intro hhg
    apply hg
    have : g = h⁻¹ := by rw [eq_inv_iff_mul_eq_one, mul_comm]; exact hhg
    rw [this]; exact H.inv_mem (by simpa using hh)
  rw [Finset.sum_eq_zero hz, mul_zero]


lemma card_ch : Fintype.card (Ch G) = Fintype.card G := by
  rw [AddChar.card_eq]; exact Fintype.card_congr Additive.ofMul.symm

/-- real counts -/
lemma count_perp_re (H : Subgroup G) :
    ∑ χ : Ch G, (if Perp H χ then (1 : ℝ) else 0) =
      (Fintype.card G : ℝ) / ((H : Set G).toFinset.card : ℝ) := by
  have h := count_perp H
  have : ((∑ χ : Ch G, (if Perp H χ then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (((Fintype.card G : ℝ) / ((H : Set G).toFinset.card : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    split_ifs <;> simp
  exact_mod_cast this

lemma half_bound (H : Subgroup G) (g : G) (hg : g ∉ H) :
    2 * ∑ χ : Ch G, (if Perp H χ ∧ ev χ g = 1 then (1 : ℝ) else 0) ≤
      ∑ χ : Ch G, (if Perp H χ then (1 : ℝ) else 0) := by
  have h0 := sum_perp_ev H g hg
  have hre : ∑ χ : Ch G, (if Perp H χ then (ev χ g).re else 0) = 0 := by
    have e : ∑ χ : Ch G, (if Perp H χ then (ev χ g).re else 0) =
        ∑ χ : Ch G, ((if Perp H χ then (1 : ℂ) else 0) * ev χ g).re :=
      Finset.sum_congr rfl (fun χ _ => by split_ifs <;> simp)
    rw [e, ← Complex.re_sum, h0, Complex.zero_re]
  have hpt : ∀ χ : Ch G, 2 * (if Perp H χ ∧ ev χ g = 1 then (1 : ℝ) else 0) -
      (if Perp H χ then (1 : ℝ) else 0) ≤ (if Perp H χ then (ev χ g).re else 0) := by
    intro χ
    by_cases hp : Perp H χ
    · by_cases he : ev χ g = 1
      · simp [hp, he]; norm_num
      · simp only [hp, he, and_false, if_false, if_true]
        have : -1 ≤ (ev χ g).re := by
          have h1 := Complex.abs_re_le_norm (ev χ g)
          rw [norm_ev] at h1
          linarith [neg_abs_le (ev χ g).re]
        linarith
    · simp [hp]
  have := Finset.sum_le_sum (fun χ (_ : χ ∈ Finset.univ) => hpt χ)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hre] at this
  linarith

section Block

variable (H : Subgroup G) (g : G)

/-- the index sent by Alice: `0` if no character in the block annihilates `H` -/
def hitN : (t : ℕ) → (Fin t → Ch G) → ℕ
  | 0, _ => 0
  | t + 1, χs => if Perp H (χs 0) then 1 else
      (if hitN t (Fin.tail χs) = 0 then 0 else hitN t (Fin.tail χs) + 1)

/-- acceptance of one block -/
def acc : (t : ℕ) → (Fin t → Ch G) → Bool
  | 0, _ => true
  | t + 1, χs => if Perp H (χs 0) then decide (ev (χs 0) g = 1) else acc t (Fin.tail χs)

/-- Bob's check of one block given the index -/
def bob (t : ℕ) (χs : Fin t → Ch G) (m : ℕ) : Bool :=
  if m = 0 then true else if h : m - 1 < t then decide (ev (χs ⟨m - 1, h⟩) g = 1) else true

lemma hitN_le (t : ℕ) (χs : Fin t → Ch G) : hitN H t χs ≤ t := by
  induction t with
  | zero => simp [hitN]
  | succ t ih =>
    simp only [hitN]
    split_ifs with h1 h2
    · omega
    · omega
    · have := ih (Fin.tail χs); omega

lemma bob_hit (t : ℕ) (χs : Fin t → Ch G) : bob g t χs (hitN H t χs) = acc H g t χs := by
  induction t with
  | zero => simp [bob, hitN, acc]
  | succ t ih =>
    by_cases hp : Perp H (χs 0)
    · simp only [hitN, acc, hp, if_true, bob]
      simp
    · simp only [hitN, acc, hp, if_false]
      rw [← ih (Fin.tail χs)]
      by_cases hm : hitN H t (Fin.tail χs) = 0
      · rw [if_pos hm, hm]; simp [bob]
      · rw [if_neg hm]
        have hle := hitN_le H t (Fin.tail χs)
        unfold bob
        rw [if_neg (by omega), if_neg hm]
        have h1 : hitN H t (Fin.tail χs) + 1 - 1 < t + 1 := by omega
        have h2 : hitN H t (Fin.tail χs) - 1 < t := by omega
        rw [dif_pos h1, dif_pos h2]
        have : (⟨hitN H t (Fin.tail χs) + 1 - 1, h1⟩ : Fin (t + 1)) =
            Fin.succ ⟨hitN H t (Fin.tail χs) - 1, h2⟩ := by
          ext; simp; omega
        rw [this]
        rfl

end Block


section Count

variable (H : Subgroup G) (g : G)

def Acc (t : ℕ) : ℝ := ∑ χs : Fin t → Ch G, (if acc H g t χs then (1 : ℝ) else 0)

def NN : ℝ := ∑ χ : Ch G, (if Perp H χ then (1 : ℝ) else 0)
def MM : ℝ := ∑ χ : Ch G, (if Perp H χ ∧ ev χ g = 1 then (1 : ℝ) else 0)

lemma sum_one_fun (t : ℕ) : ∑ _χs : Fin t → Ch G, (1 : ℝ) = (Fintype.card G : ℝ) ^ t := by
  simp [Finset.card_univ, Fintype.card_fun, card_ch]

lemma sum_not_perp : ∑ χ : Ch G, (if Perp H χ then (0 : ℝ) else 1) =
    (Fintype.card G : ℝ) - NN H := by
  unfold NN
  have : ∑ χ : Ch G, (if Perp H χ then (0 : ℝ) else 1) =
      ∑ χ : Ch G, ((1 : ℝ) - (if Perp H χ then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun χ _ => by split_ifs <;> simp)
  rw [this, Finset.sum_sub_distrib]
  simp [Finset.card_univ, card_ch]

lemma acc_rec (t : ℕ) :
    Acc H g (t + 1) = MM H g * (Fintype.card G : ℝ) ^ t + ((Fintype.card G : ℝ) - NN H) * Acc H g t := by
  unfold Acc
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Ch G)).sum_comp, Fintype.sum_prod_type]
  have hc : ∀ (c : Ch G) (ψs : Fin t → Ch G), acc H g (t + 1) ((Fin.consEquiv (fun _ : Fin (t + 1) => Ch G)) (c, ψs)) =
      if Perp H c then decide (ev c g = 1) else acc H g t ψs := by
    intro c ψs
    simp [Fin.consEquiv, acc, Fin.cons_zero, Fin.tail_cons]
  simp only [hc]
  have h2 : ∀ c : Ch G, (∑ ψs : Fin t → Ch G, (if (if Perp H c then decide (ev c g = 1) else acc H g t ψs) = true then (1 : ℝ) else 0)) =
      (if Perp H c ∧ ev c g = 1 then (1 : ℝ) else 0) * (Fintype.card G : ℝ) ^ t +
        (if Perp H c then (0 : ℝ) else 1) * ∑ ψs : Fin t → Ch G, (if acc H g t ψs then (1 : ℝ) else 0) := by
    intro c
    by_cases hp : Perp H c
    · by_cases he : ev c g = 1
      · simp [hp, he, sum_one_fun]
      · simp [hp, he]
    · simp [hp]
  simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_not_perp]
  unfold MM
  ring

lemma acc_true_of_mem (hg : g ∈ H) (t : ℕ) (χs : Fin t → Ch G) : acc H g t χs = true := by
  induction t with
  | zero => simp [acc]
  | succ t ih =>
    simp only [acc]
    split_ifs with hp
    · simp [hp g hg]
    · exact ih _

lemma Acc_mem (hg : g ∈ H) (t : ℕ) : Acc H g t = (Fintype.card G : ℝ) ^ t := by
  unfold Acc
  simp only [acc_true_of_mem H g hg, if_true]
  exact sum_one_fun t

lemma NN_le : NN H ≤ (Fintype.card G : ℝ) := by
  have := sum_not_perp H
  have h0 : 0 ≤ ∑ χ : Ch G, (if Perp H χ then (0 : ℝ) else 1) :=
    Finset.sum_nonneg (fun χ _ => by split_ifs <;> norm_num)
  linarith

lemma Acc_bound (hg : g ∉ H) (t : ℕ) :
    Acc H g t ≤ (Fintype.card G : ℝ) ^ t *
      (1 / 2 + (((Fintype.card G : ℝ) - NN H) / (Fintype.card G : ℝ)) ^ t / 2) := by
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : 2 * MM H g ≤ NN H := half_bound H g hg
  have hNle := NN_le H
  induction t with
  | zero => simp [Acc, acc]; norm_num
  | succ t ih =>
    rw [acc_rec]
    set n := (Fintype.card G : ℝ)
    set N := NN H
    have hnN : 0 ≤ n - N := by linarith
    calc MM H g * n ^ t + (n - N) * Acc H g t
        ≤ (N / 2) * n ^ t + (n - N) * (n ^ t * (1 / 2 + ((n - N) / n) ^ t / 2)) := by
          gcongr
          · linarith
      _ = n ^ (t + 1) * (1 / 2 + ((n - N) / n) ^ (t + 1) / 2) := by
          have key : ∀ q : ℝ, N = n - n * q → (N / 2) * n ^ t + (n - N) * (n ^ t * (1 / 2 + q ^ t / 2)) =
              n ^ (t + 1) * (1 / 2 + q ^ (t + 1) / 2) := by
            intro q hq; rw [hq]; ring
          exact key ((n - N) / n) (by field_simp; ring)

end Count


section Protocol

variable (G) (k : ℕ)

def tt : ℕ := 4 * k
def c0 : ℕ := Nat.log 2 (4 * k) + 1
def BB : ℕ := 2 ^ c0 k

lemma lt_BB : 4 * k < BB k := Nat.lt_pow_succ_log_self (by norm_num) _

lemma BB_pos : 0 < BB k := by unfold BB; positivity

lemma enc_lt (m1 m2 : ℕ) : m1 % BB k + BB k * (m2 % BB k) < 2 ^ (2 * c0 k) := by
  have hB := BB_pos k
  have h1 : m1 % BB k < BB k := Nat.mod_lt _ hB
  have h2 : m2 % BB k < BB k := Nat.mod_lt _ hB
  have : 2 ^ (2 * c0 k) = BB k * BB k := by unfold BB; rw [← pow_add]; ring_nf
  rw [this]
  have : BB k * (m2 % BB k) ≤ BB k * (BB k - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : BB k * (BB k - 1) + BB k = BB k * BB k := by
    have : BB k - 1 + 1 = BB k := by omega
    calc BB k * (BB k - 1) + BB k = BB k * (BB k - 1 + 1) := by ring
      _ = BB k * BB k := by rw [this]
  omega

def enc (m1 m2 : ℕ) : Fin (2 ^ (2 * c0 k)) := ⟨m1 % BB k + BB k * (m2 % BB k), enc_lt k m1 m2⟩

lemma dec1 (m1 m2 : ℕ) (h1 : m1 < BB k) (h2 : m2 < BB k) : (enc k m1 m2).val % BB k = m1 := by
  simp only [enc]
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

lemma dec2 (m1 m2 : ℕ) (h1 : m1 < BB k) (h2 : m2 < BB k) : (enc k m1 m2).val / BB k = m2 := by
  simp only [enc]
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.add_mul_div_left _ _ (BB_pos k),
    Nat.div_eq_of_lt h1, zero_add]

abbrev Om := (Fin (tt k) → Ch G) × (Fin (tt k) → Ch G)

variable {G k} in
/-- the underlying subgroup -/
def sg (H : SmallSubgroup G k) : Subgroup G := (H.val : Subgroup G)

variable {G k} in
lemma sg_mem (H : SmallSubgroup G k) (g : G) : g ∈ sg H ↔ g ∈ H.val := Iff.rfl

def strat (ω : Om G k) : ClassicalStrategy (SmallSubgroup G k) G (2 * c0 k) :=
  (fun H => enc k (hitN (sg H) (tt k) ω.1) (hitN (sg H) (tt k) ω.2),
   fun g m => bob g (tt k) ω.1 (m.val % BB k) && bob g (tt k) ω.2 (m.val / BB k))

def proto : ClassicalProtocol (SmallSubgroup G k) G (2 * c0 k) where
  weight s := ∑ ω : Om G k, if s = strat G k ω then ((Fintype.card (Om G k) : ℝ))⁻¹ else 0
  nonneg s := Finset.sum_nonneg (fun ω _ => by split_ifs <;> positivity)
  total := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have : 0 < Fintype.card (Om G k) := Fintype.card_pos
    field_simp

lemma accept_eq (H : SmallSubgroup G k) (g : G) :
    classicalAccept (proto G k) H g =
      ((Fintype.card (Om G k) : ℝ))⁻¹ * (Acc (sg H) g (tt k)) ^ 2 := by
  unfold classicalAccept proto
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hω : ∀ ω : Om G k, ∑ s : ClassicalStrategy (SmallSubgroup G k) G (2 * c0 k),
      (if s = strat G k ω then ((Fintype.card (Om G k) : ℝ))⁻¹ else 0) *
        (if s.2 g (s.1 H) = true then 1 else 0) =
      ((Fintype.card (Om G k) : ℝ))⁻¹ *
        ((if acc (sg H) g (tt k) ω.1 then (1 : ℝ) else 0) * (if acc (sg H) g (tt k) ω.2 then (1 : ℝ) else 0)) := by
    intro ω
    rw [Finset.sum_eq_single (strat G k ω)]
    · simp only [if_true]
      have hb1 : hitN (sg H) (tt k) ω.1 < BB k :=
        lt_of_le_of_lt (hitN_le _ _ _) (by unfold tt; exact lt_BB k)
      have hb2 : hitN (sg H) (tt k) ω.2 < BB k :=
        lt_of_le_of_lt (hitN_le _ _ _) (by unfold tt; exact lt_BB k)
      simp only [strat, dec1 k _ _ hb1 hb2, dec2 k _ _ hb1 hb2, bob_hit]
      cases acc (sg H) g (tt k) ω.1 <;> cases acc (sg H) g (tt k) ω.2 <;> simp
    · intro s _ hs; rw [if_neg hs, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun ω _ => hω ω), ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  unfold Acc
  rw [sq, Finset.sum_mul_sum]

lemma card_Om : (Fintype.card (Om G k) : ℝ) = ((Fintype.card G : ℝ) ^ (tt k)) ^ 2 := by
  simp [Om, Fintype.card_prod, Fintype.card_fun, card_ch, sq]

end Protocol


def trivStrat (G : Type) [CommGroup G] [Fintype G] : ClassicalStrategy (SmallSubgroup G 1) G 0 :=
  (fun _ => 0, fun g _ => decide (g = 1))

def trivProto (G : Type) [CommGroup G] [Fintype G] : ClassicalProtocol (SmallSubgroup G 1) G 0 where
  weight s := if s = trivStrat G then 1 else 0
  nonneg s := by split_ifs <;> norm_num
  total := by simp

lemma triv_accept (G : Type) [CommGroup G] [Fintype G] (H : SmallSubgroup G 1) (g : G) :
    classicalAccept (trivProto G) H g = if g = 1 then 1 else 0 := by
  unfold classicalAccept trivProto
  rw [Finset.sum_eq_single (trivStrat G)]
  · simp [trivStrat]
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma natlog_le (m : ℕ) (hm : m ≠ 0) : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
  have h := Nat.pow_log_le_self 2 hm
  have h' : ((2 : ℝ) ^ (Nat.log 2 m)) ≤ (m : ℝ) := by exact_mod_cast h
  have := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr h'
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  exact this

lemma exp_neg_four : Real.exp (-4) ≤ 1 / 50 := by
  have h1 := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (50 : ℝ) ≤ Real.exp 4 := by
    rw [h4]
    have : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
    nlinarith
  rw [Real.exp_neg]
  rw [div_eq_mul_inv, one_mul]
  exact inv_anti₀ (by norm_num) h5

lemma pow_bound (k : ℕ) (hk : 1 ≤ k) : (1 - 1 / (k : ℝ)) ^ (4 * k) ≤ 1 / 50 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk'
    linarith
  have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ))); linarith
  calc (1 - 1 / (k : ℝ)) ^ (4 * k) ≤ Real.exp (-(1 / (k : ℝ))) ^ (4 * k) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-4) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    _ ≤ 1 / 50 := exp_neg_four

end T42

/-- Theorem 4.2, p. 20: for finite abelian groups, bounded-order subgroup membership has a
one-way (Alice → Bob) public-coin randomized protocol with `O(log k)` bits and error `1/3`. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [CommGroup G] [Fintype G]
      (k : ℕ), 1 ≤ k → k ≤ Fintype.card G →
      ∃ (C : ℕ) (P : ClassicalProtocol (SmallSubgroup G k) G C),
        (C : ℝ) ≤ c * log₂ k ∧
        ComputesWithError (membership G k) (classicalAccept P) (1 / 3) := by
  refine ⟨10, by norm_num, ?_⟩
  intro G _ _ k hk _
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨0, T42.trivProto G, ?_, ?_⟩
    · simp [log₂]
    · intro H g
      rw [T42.triv_accept]
      have hbot : H.val = ⊥ := Subgroup.eq_bot_of_card_le _ H.property
      have hmem : membership G 1 H g = decide (g = 1) := by
        simp [membership, hbot]
      rw [hmem]
      constructor
      · intro h; simp at h; simp [h]
      · intro h; simp at h; simp [h]
  · refine ⟨2 * T42.c0 k, T42.proto G k, ?_, ?_⟩
    · -- cost
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hl := T42.natlog_le (4 * k) (by omega)
      have h4 : Real.logb 2 ((4 * k : ℕ) : ℝ) = 2 + Real.logb 2 k := by
        push_cast
        rw [Real.logb_mul (by norm_num) (by positivity)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      have hlk : 1 ≤ Real.logb 2 k := by
        rw [← Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
        exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr hk'
      unfold T42.c0 log₂
      push_cast
      rw [h4] at hl
      linarith
    · intro H g
      rw [T42.accept_eq, T42.card_Om]
      set n := (Fintype.card G : ℝ) with hn
      have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
      have hnt : 0 < n ^ (T42.tt k) := pow_pos hnpos _
      constructor
      · intro hm
        have hg : g ∈ T42.sg H := by simpa [membership, T42.sg] using hm
        rw [T42.Acc_mem _ _ hg]
        rw [inv_mul_cancel₀ (by positivity)]
        norm_num
      · intro hm
        have hg : g ∉ T42.sg H := by simpa [membership, T42.sg] using hm
        have hA := T42.Acc_bound (T42.sg H) g hg (T42.tt k)
        have hA0 : 0 ≤ T42.Acc (T42.sg H) g (T42.tt k) :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        -- the ratio
        set N := T42.NN (T42.sg H) with hN
        have hNeq : N = n / (((T42.sg H : Subgroup G) : Set G).toFinset.card : ℝ) :=
          T42.count_perp_re _
        set h := (((T42.sg H : Subgroup G) : Set G).toFinset.card : ℝ) with hh
        have hhpos : 0 < h := by
          have : 0 < ((T42.sg H : Subgroup G) : Set G).toFinset.card := Finset.card_pos.mpr ⟨1, by simp⟩
          rw [hh]; exact_mod_cast this
        have hhk : h ≤ k := by
          have h1 := H.property
          have : ((T42.sg H : Subgroup G) : Set G).toFinset.card = Nat.card H.val := by
            rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
          rw [hh, this]; exact_mod_cast h1
        have hq : (n - N) / n = 1 - 1 / h := by
          rw [hNeq]; field_simp
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hq0 : 0 ≤ (n - N) / n := by
          rw [hq]
          have : 1 / h ≤ 1 := by
            rw [div_le_one hhpos]
            have : (1 : ℝ) ≤ h := by
              have : 1 ≤ ((T42.sg H : Subgroup G) : Set G).toFinset.card :=
                Finset.card_pos.mpr ⟨1, by simp⟩
              rw [hh]; exact_mod_cast this
            exact this
          linarith
        have hqk : (n - N) / n ≤ 1 - 1 / (k : ℝ) := by
          rw [hq]
          have : 1 / (k : ℝ) ≤ 1 / h := one_div_le_one_div_of_le hhpos hhk
          linarith
        have hpow : ((n - N) / n) ^ (T42.tt k) ≤ 1 / 50 := by
          calc ((n - N) / n) ^ (T42.tt k) ≤ (1 - 1 / (k : ℝ)) ^ (T42.tt k) :=
                pow_le_pow_left₀ hq0 hqk _
            _ ≤ 1 / 50 := T42.pow_bound k hk
        have hratio : T42.Acc (T42.sg H) g (T42.tt k) ≤ n ^ (T42.tt k) * (51 / 100) := by
          calc T42.Acc (T42.sg H) g (T42.tt k)
              ≤ n ^ (T42.tt k) * (1 / 2 + ((n - N) / n) ^ (T42.tt k) / 2) := hA
            _ ≤ n ^ (T42.tt k) * (51 / 100) := by
                apply mul_le_mul_of_nonneg_left _ hnt.le
                linarith
        rw [inv_mul_le_iff₀ (by positivity)]
        have : T42.Acc (T42.sg H) g (T42.tt k) ^ 2 ≤ (n ^ (T42.tt k) * (51 / 100)) ^ 2 :=
          pow_le_pow_left₀ hA0 hratio 2
        nlinarith
