-- Prove2me | solution 1 for ShortPathDequant.proposition_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:10:12.33216+00:00
-- url     : https://prove2.me/submissions/7054aed0-043f-47b7-9124-c903fe7a1a60

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology

namespace T35

variable {n k : ℕ}

/-- The number of local assignments of a constraint. -/
lemma card_local (I : WCSP n k) (j : Fin I.m) :
    Fintype.card ((I.vars j) → Bool) = 2 ^ I.arity j := by
  simp [WCSP.arity]

/-- `s_j < 2^{k_j}`. -/
lemma numSat_lt (I : WCSP n k) (j : Fin I.m) : I.numSat j < 2 ^ I.arity j := by
  rw [← card_local I j]
  unfold WCSP.numSat
  obtain ⟨a, ha⟩ := (I.nontrivial j).2
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h (Finset.mem_univ a)
  rw [Finset.mem_filter] at this
  rw [this.2] at ha
  exact Bool.noConfusion ha

/-- Summing a function of the local assignment over the cube. -/
lemma sum_local (I : WCSP n k) (j : Fin I.m) (G : ((I.vars j) → Bool) → ℝ) :
    ∑ x : Cube n, G (I.localAssign x j)
      = (Fintype.card ({i // i ∉ I.vars j} → Bool) : ℝ) * ∑ a, G a := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I.vars j) (fun _ => Bool)
  have h1 : ∑ x : Cube n, G (I.localAssign x j) = ∑ x : Cube n, G (e x).1 := rfl
  rw [h1, Equiv.sum_comp e (fun p => G p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Each centered contribution averages to zero over the cube. -/
lemma sum_C (I : WCSP n k) (j : Fin I.m) : ∑ x : Cube n, I.C j x = 0 := by
  classical
  have h := sum_local I j (fun a => if I.P j a = true then -(I.w j : ℝ)
    else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j)
  have hC : ∀ x, I.C j x = (fun a => if I.P j a = true then -(I.w j : ℝ)
      else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j) (I.localAssign x j) :=
    fun x => rfl
  simp_rw [hC]
  rw [h]
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast numSat_lt I j
  have hzero : ∑ a : (I.vars j) → Bool, (if I.P j a = true then -(I.w j : ℝ)
      else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j) = 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : ((Finset.univ.filter fun a => I.P j a = true).card : ℝ) = I.numSat j := rfl
    have hc2 : ((Finset.univ.filter fun a => ¬ I.P j a = true).card : ℝ)
        = 2 ^ I.arity j - I.numSat j := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((I.vars j) → Bool)))
        (fun a => I.P j a = true)
      rw [Finset.card_univ, card_local] at this
      have h' : ((Finset.univ.filter fun a => ¬ I.P j a = true).card : ℝ)
          = ((2 ^ I.arity j : ℕ) : ℝ) - ((Finset.univ.filter fun a => I.P j a = true).card : ℝ) := by
        rw [← this]
        push_cast
        ring
      rw [h', hc1]
      push_cast
      ring
    rw [hc1, hc2]
    have hne : (2 : ℝ) ^ I.arity j - I.numSat j ≠ 0 := by linarith
    field_simp
    ring
  rw [hzero, mul_zero]

/-- `H_min ≤ 0`: the centered objective averages to zero. -/
lemma Hmin_nonpos (I : WCSP n k) : Hmin I.H ≤ 0 := by
  have hsum : ∑ x : Cube n, I.H x = 0 := by
    unfold WCSP.H
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => sum_C I j
  have hle : ∑ _x : Cube n, Hmin I.H ≤ ∑ x : Cube n, I.H x :=
    Finset.sum_le_sum fun x _ => Finset.inf'_le _ (Finset.mem_univ x)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
  nlinarith

lemma Lambda_nonneg (I : WCSP n k) (j : Fin I.m) : 0 ≤ I.Lambda j := by
  unfold WCSP.Lambda
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast numSat_lt I j
  apply div_nonneg (by positivity)
  linarith

lemma LambdaMax_nonneg (I : WCSP n k) : 0 ≤ I.LambdaMax :=
  Real.iSup_nonneg fun j => Lambda_nonneg I j

lemma deg_nonneg (I : WCSP n k) (i : Fin n) : 0 ≤ I.deg i :=
  Finset.sum_nonneg fun j _ => by exact_mod_cast (I.w_pos j).le

lemma Sigma_nonneg (I : WCSP n k) : 0 ≤ I.Sigma :=
  Finset.sum_nonneg fun i _ => deg_nonneg I i

lemma davg_nonneg (I : WCSP n k) : 0 ≤ I.davg :=
  div_nonneg (Sigma_nonneg I) (Nat.cast_nonneg n)

lemma theta_nonneg (I : WCSP n k) (η : ℝ) (hη : 0 ≤ η) : 0 ≤ I.theta η := by
  unfold WCSP.theta
  apply div_nonneg (mul_nonneg hη (abs_nonneg _))
  exact mul_nonneg (LambdaMax_nonneg I) (Sigma_nonneg I)

/-- The bit-flip map `y ↦ x ⊕ x' ⊕ y` exchanges the restricted balls centred at `x` and `x'`. -/
lemma card_restrictedBall_eq (L : Finset (Fin n)) (x x' : Cube n) (r : ℕ) :
    (restrictedBall L x r).card = (restrictedBall L x' r).card := by
  classical
  have key : ∀ (a b : Cube n) (y : Cube n) (l : Fin n),
      (b l ≠ xor (xor (b l) (a l)) (y l)) ↔ (a l ≠ y l) := by
    intro a b y l
    cases a l <;> cases b l <;> cases y l <;> simp
  have hmap : ∀ (a b : Cube n), ∀ y ∈ restrictedBall L a r,
      (fun i => xor (xor (b i) (a i)) (y i)) ∈ restrictedBall L b r := by
    intro a b y hy
    simp only [restrictedBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨fun l hl => hy1 l ((key a b y l).mp hl), ?_⟩
    have : hammingDist b (fun i => xor (xor (b i) (a i)) (y i)) = hammingDist a y := by
      unfold hammingDist
      congr 1
      exact Finset.filter_congr fun l _ => key a b y l
    rw [this]
    exact hy2
  have hinv : ∀ (a b : Cube n) (y : Cube n),
      (fun i => xor (xor (a i) (b i)) ((fun i => xor (xor (b i) (a i)) (y i)) i)) = y := by
    intro a b y
    funext l
    show xor (xor (a l) (b l)) (xor (xor (b l) (a l)) (y l)) = y l
    cases a l <;> cases b l <;> cases y l <;> rfl
  exact Finset.card_nbij' (fun y => fun i => xor (xor (x' i) (x i)) (y i))
    (fun y => fun i => xor (xor (x i) (x' i)) (y i))
    (fun y hy => hmap x x' y hy) (fun y hy => hmap x' x y hy)
    (fun y _ => hinv x x' y) (fun y _ => hinv x' x y)

/-- A restricted ball contains the flips of `x` on every `r₀`-subset of `L`, `r₀ ≤ r`. -/
lemma choose_le_card_restrictedBall (L : Finset (Fin n)) (x : Cube n) (r r₀ : ℕ)
    (hr : r₀ ≤ r) : L.card.choose r₀ ≤ (restrictedBall L x r).card := by
  classical
  rw [← Finset.card_powersetCard]
  let f : Finset (Fin n) → Cube n := fun A i => if i ∈ A then !(x i) else x i
  have hdiff : ∀ A i, x i ≠ f A i ↔ i ∈ A := by
    intro A i
    simp only [f]
    split_ifs with h <;> simp [h]
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    simp only [Finset.coe_filter, restrictedBall, Set.mem_setOf_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_coe]
    refine ⟨fun i hi => hA.1 ((hdiff A i).mp hi), ?_⟩
    have : hammingDist x (f A) = A.card := by
      unfold hammingDist
      congr 1
      ext i
      simp [hdiff A i]
    rw [this, hA.2]
    exact hr
  · intro A _ B _ hAB
    ext i
    rw [← hdiff A i, ← hdiff B i, hAB]

end T35

namespace McD

/-- The uniform average over the Boolean cube. -/
noncomputable def avg {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

/-- Sums over `Fin (n+1) → Bool` split along the first coordinate. -/
lemma sum_split {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ b : Bool, ∑ y : Fin n → Bool, F (Fin.cons b y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The moment generating function bound behind McDiarmid's inequality, for the uniform
distribution on the cube. -/
lemma mgf_bound : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ),
    (∀ x i b, |f x - f (Function.update x i b)| ≤ c i) → ∀ l : ℝ,
    ∑ x, Real.exp (l * (f x - avg f)) ≤ 2 ^ n * Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 8)
  | 0, f, c, _, l => by
      simp [avg]
  | n + 1, f, c, hf, l => by
      set fb : Bool → (Fin n → Bool) → ℝ := fun b y => f (Fin.cons b y) with hfb
      have hfb_bd : ∀ b, ∀ y i b', |fb b y - fb b (Function.update y i b')| ≤ c i.succ := by
        intro b y i b'
        simp only [hfb]
        rw [Fin.cons_update]
        exact hf _ _ _
      set g : Bool → ℝ := fun b => avg (fb b) with hg
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have havg : avg f = (g true + g false) / 2 := by
        simp only [avg, hg, hfb]
        rw [sum_split, Fintype.sum_bool]
        field_simp
        ring
      -- the first-coordinate fluctuation
      set d := g true - g false with hd
      have hd_le : |d| ≤ c 0 := by
        have hsum : d = (∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y))) / 2 ^ n := by
          simp only [hd, hg, avg, hfb]
          rw [Finset.sum_sub_distrib]
          ring
        rw [hsum, abs_div, abs_of_pos h2n, div_le_iff₀ h2n]
        calc |∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y))|
            ≤ ∑ y : Fin n → Bool, |f (Fin.cons true y) - f (Fin.cons false y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : Fin n → Bool, c 0 := by
              apply Finset.sum_le_sum
              intro y _
              have := hf (Fin.cons false y) 0 true
              rw [Fin.update_cons_zero, abs_sub_comm] at this
              exact this
          _ = c 0 * 2 ^ n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp [mul_comm]
      have hc0 : 0 ≤ c 0 := le_trans (abs_nonneg _) hd_le
      have hd2 : d ^ 2 ≤ c 0 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd_le 2
      -- induction hypothesis for each slice
      have hIH := fun b => mgf_bound n (fb b) (fun i => c i.succ) (hfb_bd b) l
      set S' := ∑ i : Fin n, c i.succ ^ 2 with hS'
      have hstep : ∀ b : Bool, ∑ y : Fin n → Bool, Real.exp (l * (fb b y - avg f))
          = Real.exp (l * (g b - avg f)) * ∑ y : Fin n → Bool, Real.exp (l * (fb b y - g b)) := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Real.exp_add]
        congr 1
        ring
      rw [sum_split]
      calc ∑ b : Bool, ∑ y : Fin n → Bool, Real.exp (l * (f (Fin.cons b y) - avg f))
          = ∑ b : Bool, Real.exp (l * (g b - avg f)) *
              ∑ y : Fin n → Bool, Real.exp (l * (fb b y - g b)) :=
            Finset.sum_congr rfl fun b _ => hstep b
        _ ≤ ∑ b : Bool, Real.exp (l * (g b - avg f)) *
              (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            apply Finset.sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_left (hIH b) (Real.exp_pos _).le
        _ = (Real.exp (l * (d / 2)) + Real.exp (-(l * (d / 2)))) *
              (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            rw [← Finset.sum_mul, Fintype.sum_bool, havg]
            congr 3
            · simp only [hd]; ring
            · simp only [hd]; ring
        _ ≤ (2 * Real.exp ((l * (d / 2)) ^ 2 / 2)) * (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Real.cosh_le_exp_half_sq (l * (d / 2))
            rw [Real.cosh_eq] at this
            linarith
        _ ≤ (2 * Real.exp (l ^ 2 * c 0 ^ 2 / 8)) * (2 ^ n * Real.exp (l ^ 2 * S' / 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Real.exp_le_exp.mpr
            have : (l * (d / 2)) ^ 2 / 2 = l ^ 2 * d ^ 2 / 8 := by ring
            rw [this]
            have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
            nlinarith
        _ = 2 ^ (n + 1) * Real.exp (l ^ 2 * (∑ i, c i ^ 2) / 8) := by
            rw [Fin.sum_univ_succ]
            have e1 : l ^ 2 * (c 0 ^ 2 + ∑ i : Fin n, c i.succ ^ 2) / 8
                = l ^ 2 * c 0 ^ 2 / 8 + l ^ 2 * S' / 8 := by
              rw [hS']
              ring
            rw [e1, Real.exp_add, pow_succ (2 : ℝ) n]
            ring

/-- McDiarmid's inequality (lower tail) for the uniform distribution on the cube. -/
lemma lower_tail {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i b, |f x - f (Function.update x i b)| ≤ c i) (t : ℝ) (ht : 0 ≤ t)
    (hS : 0 < ∑ i, c i ^ 2) :
    ((Finset.univ.filter fun x => f x - avg f ≤ -t).card : ℝ)
      ≤ 2 ^ n * Real.exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  classical
  set S := ∑ i, c i ^ 2 with hSdef
  set l := 4 * t / S with hl
  have hl0 : 0 ≤ l := by positivity
  have hmgf := mgf_bound n f c hf (-l)
  have h1 : ((Finset.univ.filter fun x => f x - avg f ≤ -t).card : ℝ) * Real.exp (l * t)
      ≤ ∑ x, Real.exp (-l * (f x - avg f)) := by
    calc ((Finset.univ.filter fun x => f x - avg f ≤ -t).card : ℝ) * Real.exp (l * t)
        = ∑ _x ∈ Finset.univ.filter (fun x => f x - avg f ≤ -t), Real.exp (l * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => f x - avg f ≤ -t),
            Real.exp (-l * (f x - avg f)) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_filter] at hx
          apply Real.exp_le_exp.mpr
          nlinarith [hx.2]
      _ ≤ ∑ x, Real.exp (-l * (f x - avg f)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le
  have h2 := h1.trans hmgf
  have hexp : (-l) ^ 2 * S / 8 - l * t = -(2 * t ^ 2 / S) := by
    rw [hl]
    field_simp
    ring
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub, hexp] at h2
  exact h2

end McD

namespace P44

variable {n k : ℕ}

lemma sum_H (I : WCSP n k) : ∑ x : Cube n, I.H x = 0 := by
  unfold WCSP.H
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => T35.sum_C I j

lemma localAssign_update_of_not_mem (I : WCSP n k) (j : Fin I.m) (x : Cube n) (i : Fin n)
    (b : Bool) (hi : i ∉ I.vars j) :
    I.localAssign (Function.update x i b) j = I.localAssign x j := by
  funext l
  simp only [WCSP.localAssign]
  rw [Function.update_of_ne]
  intro h
  exact hi (h ▸ l.2)

lemma C_diff (I : WCSP n k) (j : Fin I.m) (x x' : Cube n) :
    |I.C j x - I.C j x'| ≤ I.Lambda j * I.w j := by
  have hs : (I.numSat j : ℝ) < 2 ^ I.arity j := by exact_mod_cast T35.numSat_lt I j
  have hpos : (0 : ℝ) < 2 ^ I.arity j - I.numSat j := by linarith
  have hw : (0 : ℝ) < I.w j := by exact_mod_cast I.w_pos j
  have hΛw : I.Lambda j * I.w j
      = I.w j + (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j := by
    unfold WCSP.Lambda
    field_simp
    ring
  have hnn : 0 ≤ (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j := by positivity
  rw [hΛw]
  unfold WCSP.C
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma H_diff (I : WCSP n k) (x : Cube n) (i : Fin n) (b : Bool) :
    |I.H x - I.H (Function.update x i b)| ≤ I.LambdaMax * I.deg i := by
  classical
  unfold WCSP.H
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (I.C j x - I.C j (Function.update x i b))|
      ≤ ∑ j, |I.C j x - I.C j (Function.update x i b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (if i ∈ I.vars j then I.LambdaMax * I.w j else 0) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hij
        · exact (C_diff I j _ _).trans (mul_le_mul_of_nonneg_right
            (le_ciSup (Finite.bddAbove_range _) j) (by exact_mod_cast (I.w_pos j).le))
        · have : I.C j (Function.update x i b) = I.C j x := by
            unfold WCSP.C
            rw [localAssign_update_of_not_mem I j x i b hij]
          rw [this, sub_self, abs_zero]
    _ = I.LambdaMax * I.deg i := by
        rw [← Finset.sum_filter, WCSP.deg, Finset.mul_sum]

end P44

/-- **Proposition 4.4** (McDiarmid threshold-set bound), arXiv:2604.12131v1, p. 20 (PDF 22):
for every weighted MAX-k-CSP instance with `m ≥ 1` constraints on `n` variables and every
`η ∈ (0, 1)`, `|T_η| ≤ 2^{(1−γ_η)n}` with
`γ_η = (2(1 − η)²/ln 2) · (1/(Λ_max² D)) · (|H_min|/Σ)²`. -/
theorem solution {n k : ℕ} (I : WCSP n k) (hm : 0 < I.m) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) :
    ((thresholdSet I.H η).card : ℝ) ≤ 2 ^ ((1 - I.gamma η) * n) := by
  classical
  have hT_le : ((thresholdSet I.H η).card : ℝ) ≤ 2 ^ (n : ℝ) := by
    have h1 : (thresholdSet I.H η).card ≤ Fintype.card (Cube n) := Finset.card_le_univ _
    have h2 : (Fintype.card (Cube n) : ℝ) = 2 ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      simp [Cube]
    rw [← h2]
    exact_mod_cast h1
  by_cases hγ : I.gamma η = 0
  · rw [hγ, sub_zero, one_mul]
    exact hT_le
  -- the nondegenerate case
  have hΛ : I.LambdaMax ≠ 0 := by
    intro h
    apply hγ
    simp [WCSP.gamma, h]
  have hD : I.D ≠ 0 := by
    intro h
    apply hγ
    simp [WCSP.gamma, h]
  have hSig : I.Sigma ≠ 0 := by
    intro h
    apply hγ
    simp [WCSP.gamma, h]
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    apply hD
    simp [WCSP.D, h]
  have hsd : ∑ i, I.deg i ^ 2 ≠ 0 := by
    intro h
    apply hD
    simp [WCSP.D, h]
  have hsd0 : 0 < ∑ i, I.deg i ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hsd)
  set c : Fin n → ℝ := fun i => I.LambdaMax * I.deg i with hc
  have hS : ∑ i, c i ^ 2 = I.LambdaMax ^ 2 * ∑ i, I.deg i ^ 2 := by
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS0 : 0 < ∑ i, c i ^ 2 := by
    rw [hS]
    have : 0 < I.LambdaMax ^ 2 := by positivity
    positivity
  have hH0 := T35.Hmin_nonpos I
  set t := (1 - η) * |Hmin I.H| with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (abs_nonneg _)
  have htail := McD.lower_tail I.H c (fun x i b => P44.H_diff I x i b) t ht0 hS0
  have havg : McD.avg I.H = 0 := by
    simp [McD.avg, P44.sum_H I]
  have hset : thresholdSet I.H η = Finset.univ.filter fun x => I.H x - McD.avg I.H ≤ -t := by
    unfold thresholdSet
    apply Finset.filter_congr
    intro x _
    rw [havg, sub_zero, ht, abs_of_nonpos hH0]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine htail.trans (le_of_eq ?_)
  -- `2^n exp(-2t²/S) = 2^{(1-γ)n}`
  rw [Real.rpow_def_of_pos two_pos, show (2 : ℝ) ^ n = Real.exp (n * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log two_pos], ← Real.exp_add]
  congr 1
  rw [hS, ht]
  unfold WCSP.gamma WCSP.D
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  ring
