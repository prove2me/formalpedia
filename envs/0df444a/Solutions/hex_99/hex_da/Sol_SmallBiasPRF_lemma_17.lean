-- Prove2me | solution 1 for SmallBiasPRF.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T03:31:15.186485+00:00
-- url     : https://prove2.me/submissions/aa6a81b9-9de9-4d69-8342-ad832a8335c4

import Mathlib
import Definitions.hex_2f.hex_1b.Def_SmallBiasPRF_Lambda

open SmallBiasPRF

namespace P2MHole01_60db48f4
universe u_1
/- For x in the 3-element ring ZMod 3, x.val % 2 is 1 exactly when x = 1. -/
lemma zmod3_odd_iff (x : ZMod 3) : x.val % 2 = (if x = 1 then 1 else 0 : ℕ) := by
  have hcast : x = (x.val : ZMod 3) := Eq.symm (ZMod.natCast_zmod_val x)
  rw [hcast]
  have hv : x.val < 3 := ZMod.val_lt x
  interval_cases x.val
  all_goals { simp; try decide }

/- (∑ a ∈ B, f a) % 2 = (∑ a ∈ B, f a % 2) % 2. -/
lemma finset_sum_mod2 {α : Type u_1} (B : Finset α) (f : α → ℕ) :
    (∑ a ∈ B, f a) % 2 = (∑ a ∈ B, f a % 2) % 2 := by
  have hdecomp (a : α) : f a = f a % 2 + 2 * (f a / 2) :=
    (Nat.mod_add_div (f a) 2).symm
  calc (∑ a ∈ B, f a) % 2
    _ = (∑ a ∈ B, (f a % 2 + 2 * (f a / 2))) % 2 := by
      rw [show (∑ a ∈ B, f a) = (∑ a ∈ B, (f a % 2 + 2 * (f a / 2))) from
        Finset.sum_congr rfl (fun a _ => hdecomp a)]
    _ = (∑ a ∈ B, f a % 2 + ∑ a ∈ B, 2 * (f a / 2)) % 2 := by
      rw [Finset.sum_add_distrib]
    _ = (∑ a ∈ B, f a % 2 + 2 * (∑ a ∈ B, f a / 2)) % 2 := by
      rw [show (∑ a ∈ B, 2 * (f a / 2)) = 2 * (∑ a ∈ B, f a / 2) from
        (Finset.mul_sum B (fun a => f a / 2) (2 : ℕ)).symm]
    _ = ((∑ a ∈ B, f a % 2) + 2 * (∑ a ∈ B, f a / 2)) % 2 := rfl
    _ = ((∑ a ∈ B, f a % 2) % 2 + (2 * (∑ a ∈ B, f a / 2)) % 2) % 2 := by
      rw [Nat.add_mod]
    _ = ((∑ a ∈ B, f a % 2) % 2 + 0) % 2 := by
      rw [Nat.mul_mod, Nat.mod_self]
      simp [Nat.zero_mul, Nat.zero_mod]
    _ = (∑ a ∈ B, f a % 2) % 2 := by
      simp [Nat.add_zero, Nat.mod_mod]

/- The fibre {a ∈ B : S a + ρ = 1} is {a ∈ B : S a = 1 - ρ}, so its card is countVal B S (1 - ρ). -/
lemma fibre_card {α : Type u_1} (B : Finset α) (S : α → ZMod 3) (ρ : ZMod 3) :
    (B.filter (fun a => S a + ρ = 1)).card = countVal B S (1 - ρ) := by
  have hp (a : α) : S a + ρ = 1 ↔ S a = 1 - ρ := by
    constructor
    · intro h; rw [← h]; ring_nf
    · intro h; rw [h]; ring_nf
  have h : (B.filter (fun a => S a + ρ = 1)) = (B.filter (fun a => S a = 1 - ρ)) := by
    ext a
    simp [hp]
  rw [h, countVal]

/- Under the parity agreement, countVal B S (1 - ρ) has the same parity as countVal B S 1, for every ρ. -/
lemma parity_one_minus_rho {α : Type u_1} (B : Finset α) (S : α → ZMod 3) (ρ : ZMod 3)
    (h : IsNoncontracting B S) : (countVal B S (1 - ρ)) % 2 = countVal B S 1 % 2 := by
  rcases h with ⟨h01, h12⟩
  have hcast : ρ = (ρ.val : ZMod 3) := Eq.symm (ZMod.natCast_zmod_val ρ)
  rw [hcast]
  have hv : ρ.val < 3 := ZMod.val_lt ρ
  have h0 : (1 - (0 : ZMod 3)) = (1 : ZMod 3) := by decide
  have h1 : (1 - (1 : ZMod 3)) = (0 : ZMod 3) := by decide
  have h2 : (1 - (2 : ZMod 3)) = (2 : ZMod 3) := by decide
  interval_cases ρ.val
  all_goals {
    simp [h0, h1, h2]
    try exact h01
    try exact h12.symm
    try rfl
  }

theorem solution {α : Type u_1} (B : Finset α) (S : α → ZMod (3 : ℕ)) (h : IsNoncontracting B S) :
  ∑ ρ : ZMod (3 : ℕ), ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val =
    (3 : ℝ) * (-1 : ℝ) ^ (countVal B S (1 : ZMod (3 : ℕ)) % (2 : ℕ)) := by
  -- For each ρ, the product equals the ρ-independent constant (-1)^(countVal B S 1 % 2)
  have hterm (ρ : ZMod 3) : (∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val) =
      (-1 : ℝ) ^ (countVal B S 1 % 2) := by
    calc (∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val)
      _ = (-1 : ℝ) ^ (∑ a ∈ B, (S a + ρ).val) :=
        Finset.prod_pow_eq_pow_sum B (fun a => (S a + ρ).val) (-1 : ℝ)
      _ = (-1 : ℝ) ^ ((∑ a ∈ B, (S a + ρ).val) % 2) :=
        neg_one_pow_eq_pow_mod_two (∑ a ∈ B, (S a + ρ).val)
      _ = (-1 : ℝ) ^ (((∑ a ∈ B, (S a + ρ).val % 2)) % 2) := by
        rw [finset_sum_mod2 B (fun a => (S a + ρ).val)]
      _ = (-1 : ℝ) ^ ((∑ a ∈ B, (if S a + ρ = 1 then 1 else 0)) % 2) := by
        rw [show (∑ a ∈ B, (S a + ρ).val % 2) = (∑ a ∈ B, (if S a + ρ = 1 then 1 else 0)) from
          Finset.sum_congr rfl (fun a _ => zmod3_odd_iff (S a + ρ))]
      _ = (-1 : ℝ) ^ ((B.filter (fun a => S a + ρ = 1)).card % 2) := by
        rw [show (∑ a ∈ B, (if S a + ρ = 1 then 1 else 0)) = (B.filter (fun a => S a + ρ = 1)).card from
          Eq.symm (Finset.card_filter (fun a => S a + ρ = 1) B)]
      _ = (-1 : ℝ) ^ ((countVal B S (1 - ρ)) % 2) := by
        rw [fibre_card B S ρ]
      _ = (-1 : ℝ) ^ (countVal B S 1 % 2) := by
        rw [parity_one_minus_rho B S ρ h]
  -- So the sum over the three ρ is 3 times that constant
  have hsum : (∑ ρ : ZMod 3, (∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val)) =
      (∑ ρ : ZMod 3, (-1 : ℝ) ^ (countVal B S 1 % 2)) := by
    rw [show (fun ρ => ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val) =
          (fun ρ => (-1 : ℝ) ^ (countVal B S 1 % 2)) from funext hterm]
  rw [hsum]
  norm_num
end P2MHole01_60db48f4

-- Each product `∏_{a∈B} (-1)^{(S a + ρ).val}` collapses to the sign of one count, because the
-- representative of `(r + ρ) mod 3` is odd exactly for `r = 1 - ρ`.
-- Condition (14): all three count parities agree, hence the three products are equal and their
-- sum is `3` times any one of them (the one at `ρ = 0`, i.e. the sign of `C_{B,1}(S)`).
-- riskiest
theorem sum_noncontracting {α : Type*} (B : Finset α) (S : α → ZMod 3) (h : IsNoncontracting B S) :
    ∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val = 3 * (-1 : ℝ) ^ (countVal B S 1 % 2) := by
  (first | exact P2MHole01_60db48f4.solution B S h | (apply P2MHole01_60db48f4.solution <;> assumption))

namespace P2MHole02_162718b9
universe u_1
-- (-1 : ℝ) ^ n = 1 if n even, -1 if n odd
lemma neg_one_pow_parity (n : ℕ) : (-1 : ℝ) ^ n = (if n % 2 = 0 then (1 : ℝ) else -1) := by
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  rw [hn, pow_add, pow_mul, pow_two]
  simp
  split_ifs with h
  · rw [h]
    norm_num
  · have h2 : n % 2 = 1 := by omega
    rw [h2]
    norm_num

-- ZMod 3 has exactly three elements: 0, 1, 2
lemma zmod3_univ : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
  decide

-- For x : ZMod 3, x = (x.val : ℕ)
lemma zmod3_eq_val (x : ZMod 3) : x = (x.val : ℕ) := by
  have h : x ∈ ({0, 1, 2} : Finset (ZMod 3)) := by
    rw [← zmod3_univ]
    exact Finset.mem_univ x
  rcases Finset.mem_insert.mp h with (h0 | h12)
  · rcases h0 with rfl
    decide
  · rcases Finset.mem_insert.mp h12 with (h1 | h2)
    · rcases h1 with rfl
      decide
    · rcases Finset.mem_singleton.mp h2 with rfl
      decide

-- Key term lemma: the power is -1 iff S a = 1 - ρ
lemma neg_one_pow_zmod3 {α : Type u_1} (S : α → ZMod 3) (a : α) (ρ : ZMod 3) :
    (-1 : ℝ) ^ (S a + ρ).val = (if S a = 1 - ρ then (-1 : ℝ) else 1) := by
  have he : S a = 1 - ρ ↔ S a + ρ = 1 := by
    constructor
    · intro h; rw [h]; ring
    · intro h; exact eq_sub_of_add_eq h
  have hcond : (if S a = 1 - ρ then (-1 : ℝ) else 1) = (if S a + ρ = 1 then (-1 : ℝ) else 1) := by
    simp [he]
  rw [hcond]
  have hx : S a + ρ = 0 ∨ S a + ρ = 1 ∨ S a + ρ = 2 := by
    have h : S a + ρ ∈ ({0, 1, 2} : Finset (ZMod 3)) := by
      rw [← zmod3_univ]
      exact Finset.mem_univ (S a + ρ)
    simp at h
    tauto
  rcases hx with (h0 | h1 | h2)
  · have hv : (S a + ρ).val = 0 := by rw [h0]; decide
    have hne : (0 : ZMod 3) ≠ 1 := by decide
    rw [hv]
    simp [h0, hne]
  · have hv : (S a + ρ).val = 1 := by rw [h1]; decide
    rw [hv]
    simp [h1]
  · have hv : (S a + ρ).val = 2 := by rw [h2]; decide
    have hne : (2 : ZMod 3) ≠ 1 := by decide
    rw [hv]
    simp [h2, hne]

-- List helper: product of (if p a then -1 else 1) over a list = (-1)^(count of p)
lemma list_neg_one_prod_sum {α : Type u_1} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map (fun a => if p a then (-1 : ℝ) else 1)).prod =
      (-1 : ℝ)^((l.map (fun a => if p a then 1 else 0)).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ih]
    by_cases hp : p a
    · simp [hp, pow_one]
      ring
    · simp [hp, pow_zero]

-- The product over B of (if p a then -1 else 1) equals (-1) raised to the count
lemma prod_neg_one_count {α : Type u_1} (B : Finset α) (p : α → Prop) [DecidablePred p] :
    ∏ a ∈ B, (if p a then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (B.filter p).card := by
  have hl : (∏ a ∈ B, (if p a then (-1 : ℝ) else 1) : ℝ) =
      (B.toList.map (fun a => if p a then (-1 : ℝ) else 1)).prod := by
    simp
  have hs : (∑ a ∈ B, (if p a then 1 else 0) : ℕ) =
      (B.toList.map (fun a => if p a then 1 else 0)).sum := by
    simp
  have hcard : (B.filter p).card = ∑ a ∈ B, (if p a then 1 else 0) := by
    rw [Finset.card_filter]
  rw [hl, hcard, hs]
  exact list_neg_one_prod_sum (B.toList) p

-- The sum over ρ : ZMod 3 of f is f 0 + f 1 + f 2
lemma sum_zmod3 (f : ZMod 3 → ℝ) : (∑ ρ : ZMod 3, f ρ) = f 0 + f 1 + f 2 := by
  have hsum_univ : (∑ ρ : ZMod 3, f ρ) = (∑ ρ ∈ (Finset.univ : Finset (ZMod 3)), f ρ) := rfl
  rw [hsum_univ]
  have huniv : (Finset.univ : Finset (ZMod 3)) = ({0, 1, 2} : Finset (ZMod 3)) := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
  ring

-- The three-shift evaluation: sum over ρ of the parity test at (1 - ρ)
lemma parity_sum_explicit {α : Type u_1} (B : Finset α) (S : α → ZMod 3) :
    (∑ ρ : ZMod 3, ((if countVal B S (1 - ρ) % 2 = 0 then (1 : ℝ) else -1) : ℝ)) =
      (if countVal B S 1 % 2 = 0 then (1 : ℝ) else -1) +
      (if countVal B S 0 % 2 = 0 then (1 : ℝ) else -1) +
      (if countVal B S 2 % 2 = 0 then (1 : ℝ) else -1) := by
  have h0 : (1 : ZMod 3) - 0 = 1 := by decide
  have h1 : (1 : ZMod 3) - 1 = 0 := by decide
  have h2 : (1 : ZMod 3) - 2 = 2 := by decide
  rw [sum_zmod3]
  simp [h0, h1, h2]

-- Main theorem
theorem solution {α : Type u_1} (B : Finset α) (S : α → ZMod (3 : ℕ)) (h : ¬IsNoncontracting B S) :
  ∑ ρ : ZMod (3 : ℕ), ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val = (1 : ℝ) ∨
    ∑ ρ : ZMod (3 : ℕ), ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val = (-1 : ℝ) := by
  -- Step 1: rewrite each product as (-1) ^ countVal B S (1 - ρ)
  have hstep1 : (∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val : ℝ) =
      ∑ ρ : ZMod 3, ((-1 : ℝ) ^ countVal B S (1 - ρ)) := by
    apply Finset.sum_congr rfl
    intro ρ _
    calc
      (∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val) =
          (∏ a ∈ B, ((if S a = 1 - ρ then (-1 : ℝ) else 1) : ℝ)) := by
        rw [Finset.prod_congr rfl (fun a _ => neg_one_pow_zmod3 S a ρ)]
      _ = (-1 : ℝ) ^ (B.filter (fun a => S a = 1 - ρ)).card := by
        rw [prod_neg_one_count]
      _ = (-1 : ℝ) ^ countVal B S (1 - ρ) := by
        congr 1
        <;> simp [countVal]
  -- Step 2: convert (-1) ^ n to the parity test
  have hstep2 : (∑ ρ : ZMod 3, ((-1 : ℝ) ^ countVal B S (1 - ρ)) : ℝ) =
      ∑ ρ : ZMod 3, ((if countVal B S (1 - ρ) % 2 = 0 then (1 : ℝ) else -1) : ℝ) := by
    apply Finset.sum_congr rfl
    intro ρ _
    exact neg_one_pow_parity (countVal B S (1 - ρ))
  -- Step 3: evaluate the sum explicitly
  have hstep3 : (∑ ρ : ZMod 3, ((if countVal B S (1 - ρ) % 2 = 0 then (1 : ℝ) else -1) : ℝ)) =
      (if countVal B S 1 % 2 = 0 then (1 : ℝ) else -1) +
      (if countVal B S 0 % 2 = 0 then (1 : ℝ) else -1) +
      (if countVal B S 2 % 2 = 0 then (1 : ℝ) else -1) :=
    parity_sum_explicit B S
  -- Step 4: use ¬IsNoncontracting: not all three parities are equal,
  -- so among (c0 % 2, c1 % 2, c2 % 2) ∈ {0, 1}^3 not all equal,
  -- and the sum of the three ±1 terms is 1 (two even one odd) or -1 (one even two odd)
  have hpar : ¬(countVal B S 0 % 2 = countVal B S 1 % 2 ∧
                countVal B S 1 % 2 = countVal B S 2 % 2) := h
  have : (countVal B S 0) % 2 = 0 ∨ (countVal B S 0) % 2 = 1 := by omega
  have : (countVal B S 1) % 2 = 0 ∨ (countVal B S 1) % 2 = 1 := by omega
  have : (countVal B S 2) % 2 = 0 ∨ (countVal B S 2) % 2 = 1 := by omega
  rw [hstep1, hstep2, hstep3]
  rcases ‹(countVal B S 0) % 2 = 0 ∨ (countVal B S 0) % 2 = 1› with (h0 | h0) <;>
  rcases ‹(countVal B S 1) % 2 = 0 ∨ (countVal B S 1) % 2 = 1› with (h1 | h1) <;>
  rcases ‹(countVal B S 2) % 2 = 0 ∨ (countVal B S 2) % 2 = 1› with (h2 | h2) <;>
  (try {
    exfalso
    apply hpar
    constructor
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
  }) <;>
  (try {
    simp [h0, h1, h2]
  })
end P2MHole02_162718b9

-- Contracting: exactly one count parity differs, so among the three `±1` products two agree and
-- one does not, and the sum is `1` or `-1`.
theorem sum_contradicting {α : Type*} (B : Finset α) (S : α → ZMod 3) (h : ¬ IsNoncontracting B S) :
    ∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val = 1 ∨
      ∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val = -1 := by
  (first | exact P2MHole02_162718b9.solution B S h | (apply P2MHole02_162718b9.solution <;> assumption))

-- `Λ_B(S)` is `1/3` times the sum, and `|a · b| = |a| · |b|` with `|(1/3 : ℝ)| = 1/3`.
theorem abs_eq_div {α : Type*} (B : Finset α) (S : α → ZMod 3) :
    |Lambda B S| = |∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val| / 3 := by
  simp [Lambda, abs_mul]
  exact mul_comm _ _

/-- **Lemma 17** (contraction values), p.24 (PDF p.27).
Dinur–Ishai, *Towards Asymptotically Optimal Pseudorandom Functions: Linear-Size Circuits with
Exponentially Small Bias*, STOC 2027 submission (version of 2026-11-03, sha256 65dbd47e…), Lemma 17, p.24 (PDF p.27).

Let `B` be nonempty and `S : B → 𝔽₃`. If `C_{B,0}(S) mod 2 = C_{B,1}(S) mod 2 = C_{B,2}(S) mod 2`
(condition (14)), then `|Λ_B(S)| = 1`. Otherwise `|Λ_B(S)| = 1/3`.

**Formalization Note.** `B` is a nonempty finite subset of an arbitrary type `α` (in the paper
`B ⊆ A ⊆ {0,1}ⁿ`); `Λ_B` and `C_{B,r}` depend only on the values `S(a)`, `a ∈ B`, of a total
function `S : α → ZMod 3`. -/
theorem solution {α : Type*} (B : Finset α) (hB : B.Nonempty) (S : α → ZMod 3) :
    (IsNoncontracting B S → |Lambda B S| = 1) ∧
      (¬ IsNoncontracting B S → |Lambda B S| = 1 / 3) := by
  constructor
  · intro h
    calc
      |Lambda B S| = |∑ ρ : ZMod 3, ∏ a ∈ B, (-1 : ℝ) ^ (S a + ρ).val| / 3 := by
        rw [abs_eq_div B S]
      _ = |3 * (-1 : ℝ) ^ (countVal B S 1 % 2)| / 3 := by
        rw [sum_noncontracting B S h]
      _ = 3 / 3 := by
        rw [abs_mul, abs_pow]
        norm_num
      _ = 1 := by
        norm_num
  · intro h
    rcases sum_contradicting B S h with hsum | hsum
    · rw [abs_eq_div B S, hsum]
      norm_num
    · rw [abs_eq_div B S, hsum]
      norm_num
