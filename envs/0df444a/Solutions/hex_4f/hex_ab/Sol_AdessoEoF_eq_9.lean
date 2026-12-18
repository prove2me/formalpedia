-- Prove2me | solution 1 for AdessoEoF.eq_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:52:04.348948+00:00
-- url     : https://prove2.me/submissions/04f976fa-67b1-49b8-bd7f-68b88b742457
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Theorems.hex_b5.hex_58.Thm_AdessoEoF_theorem_1
import Theorems.hex_f3.hex_83.Thm_AdessoEoF_theorem_2

open scoped ENNReal ComplexConjugate ComplexOrder

open AdessoEoF

namespace WE9

section Lin

variable {MA MB : Type} [DecidableEq MA] [DecidableEq MB]

lemma eprOp_hasSum (o : Bool) (t : ℝ) (j : MA) (k : MB) {g : ℕ → BiIdx MA MB → ℂ}
    {f : BiIdx MA MB → ℂ} (h : ∀ x, HasSum (fun n => g n x) (f x)) (z : BiIdx MA MB) :
    HasSum (fun n => eprOp o t j k (g n) z) (eprOp o t j k f z) := by
  cases o
  · simp only [eprOp, Bool.false_eq_true, if_false, aA, bBdag, lowerM, raiseM]
    refine (((h _).mul_left _).mul_left _).sub ?_
    by_cases hz : z.2 k = 0
    · simp only [hz, if_true]; exact hasSum_zero
    · simp only [hz, if_false]; exact (h _).mul_left _
  · simp only [eprOp, if_true, bB, aAdag, lowerM, raiseM]
    refine (((h _).mul_left _).mul_left _).sub ?_
    by_cases hz : z.1 j = 0
    · simp only [hz, if_true]; exact hasSum_zero
    · simp only [hz, if_false]; exact (h _).mul_left _

lemma eprOp_smul (o : Bool) (t : ℝ) (j : MA) (k : MB) (c : ℂ) (f : BiIdx MA MB → ℂ)
    (z : BiIdx MA MB) : eprOp o t j k (fun x => c * f x) z = c * eprOp o t j k f z := by
  cases o
  · simp only [eprOp, Bool.false_eq_true, if_false, aA, bBdag, lowerM, raiseM]
    split_ifs <;> ring
  · simp only [eprOp, if_true, bB, aAdag, lowerM, raiseM]
    split_ifs <;> ring

lemma trace_decomp (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) (p : ℕ → ℝ) (ψ : ℕ → BiIdx MA MB → ℂ)
    (hd : IsPureDecomp ρ p ψ) (o : Bool) (t : ℝ) (j : MA) (k : MB) :
    eprTrace o t j k ρ = ∑' n, ENNReal.ofReal (p n) * eprExp o t j k (ψ n) := by
  obtain ⟨hp0, -, -, hρ⟩ := hd
  set O := eprOp o t j k with hO
  have step1 : ∀ y x, HasSum (fun n => (p n : ℂ) * conj (ψ n y) * ψ n x) (conj (ρ y x)) := by
    intro y x
    have := (hρ y x).star
    simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal] at this
    convert this using 1
    all_goals (funext n; ring)
  have step2 : ∀ y z, HasSum (fun n => (p n : ℂ) * conj (ψ n y) * O (ψ n) z)
      (O (fun x => conj (ρ y x)) z) := by
    intro y z
    have := eprOp_hasSum o t j k (g := fun n x => (p n : ℂ) * conj (ψ n y) * ψ n x) (step1 y) z
    convert this using 1
    funext n
    rw [hO, eprOp_smul]
  have step3 : ∀ y z, HasSum (fun n => ((p n : ℂ) * conj (O (ψ n) z)) * ψ n y)
      (conj (O (fun x => conj (ρ y x)) z)) := by
    intro y z
    have := (step2 y z).star
    simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal] at this
    convert this using 1
    all_goals (funext n; ring)
  have step4 : ∀ z, HasSum (fun n => (p n : ℂ) * (O (ψ n) z * conj (O (ψ n) z)))
      (O (fun y => conj (O (fun x => conj (ρ y x)) z)) z) := by
    intro z
    have := eprOp_hasSum o t j k (g := fun n y => ((p n : ℂ) * conj (O (ψ n) z)) * ψ n y)
      (f := fun y => conj (O (fun x => conj (ρ y x)) z)) (fun y => step3 y z) z
    convert this using 1
    funext n
    rw [hO, eprOp_smul]
    ring
  have step5 : ∀ z, HasSum (fun n => p n * ‖O (ψ n) z‖ ^ 2)
      ((O (fun y => conj (O (fun x => conj (ρ y x)) z)) z).re) := by
    intro z
    have := Complex.hasSum_re (step4 z)
    have e : (fun n => ((p n : ℂ) * (O (ψ n) z * conj (O (ψ n) z))).re) =
        fun n => p n * ‖O (ψ n) z‖ ^ 2 := by
      funext n
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [e] at this
    exact this
  unfold eprTrace traceSandwich eprExp
  rw [← hO]
  calc ∑' z, ENNReal.ofReal (O (fun y => conj (O (fun x => conj (ρ y x)) z)) z).re
      = ∑' z, ∑' n, ENNReal.ofReal (p n * ‖O (ψ n) z‖ ^ 2) := by
        congr 1; funext z
        rw [← (step5 z).tsum_eq]
        exact ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hp0 n) (by positivity))
          (step5 z).summable
    _ = ∑' n, ∑' z, ENNReal.ofReal (p n * ‖O (ψ n) z‖ ^ 2) := ENNReal.tsum_comm
    _ = ∑' n, ENNReal.ofReal (p n) * ∑' z, ENNReal.ofReal (‖O (ψ n) z‖ ^ 2) := by
        congr 1; funext n
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext z
        rw [ENNReal.ofReal_mul (hp0 n)]

lemma energy_decomp [Fintype MA] [Fintype MB] (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) (p : ℕ → ℝ)
    (ψ : ℕ → BiIdx MA MB → ℂ) (hd : IsPureDecomp ρ p ψ) :
    energyMat ρ = ∑' n, ENNReal.ofReal (p n) * energyVec (ψ n) := by
  obtain ⟨hp0, -, -, hρ⟩ := hd
  have h1 : ∀ x, HasSum (fun n => (totalN x : ℝ) * (p n * ‖ψ n x‖ ^ 2))
      ((totalN x : ℝ) * (ρ x x).re) := by
    intro x
    have := Complex.hasSum_re (hρ x x)
    have e : (fun n => ((p n : ℂ) * ψ n x * conj (ψ n x)).re) = fun n => p n * ‖ψ n x‖ ^ 2 := by
      funext n
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [e] at this
    exact this.mul_left _
  unfold energyMat energyVec
  calc ∑' x, ENNReal.ofReal ((totalN x : ℝ) * (ρ x x).re)
      = ∑' x, ∑' n, ENNReal.ofReal ((totalN x : ℝ) * (p n * ‖ψ n x‖ ^ 2)) := by
        congr 1; funext x
        rw [← (h1 x).tsum_eq]
        exact ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp0 n) (by positivity)))
          (h1 x).summable
    _ = ∑' n, ∑' x, ENNReal.ofReal ((totalN x : ℝ) * (p n * ‖ψ n x‖ ^ 2)) := ENNReal.tsum_comm
    _ = ∑' n, ENNReal.ofReal (p n) * ∑' x, ENNReal.ofReal ((totalN x : ℝ) * ‖ψ n x‖ ^ 2) := by
        congr 1; funext n
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext x
        rw [← ENNReal.ofReal_mul (hp0 n)]
        congr 1; ring

lemma comp_energy_lt [Fintype MA] [Fintype MB] (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) (p : ℕ → ℝ)
    (ψ : ℕ → BiIdx MA MB → ℂ) (hd : IsPureDecomp ρ p ψ) (hE : energyMat ρ < ⊤) (n : ℕ)
    (hn : 0 < p n) : energyVec (ψ n) < ⊤ := by
  rw [energy_decomp ρ p ψ hd] at hE
  have h1 : ENNReal.ofReal (p n) * energyVec (ψ n) < ⊤ :=
    lt_of_le_of_lt (ENNReal.le_tsum n) hE
  have h2 : ENNReal.ofReal (p n) ≠ 0 := by simpa using hn
  exact ENNReal.lt_top_of_mul_ne_top_right h1.ne h2

lemma sum_p_one (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : HasSum p 1) :
    ∑' n, ENNReal.ofReal (p n) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hp1.summable, hp1.tsum_eq, ENNReal.ofReal_one]

end Lin

section Part1

lemma part1 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hE : energyMat ρ < ⊤) (q t : ℝ) (hq : 0 < q)
    (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * dt t q) ≤
      EF ρ + ENNReal.ofReal (lam q t) * eprTrace false t () () ρ := by
  unfold EF
  simp only [ENNReal.iInf_add]
  refine le_iInf fun p => le_iInf fun ψ => le_iInf fun hd => ?_
  rw [trace_decomp ρ p ψ hd]
  have hp0 := hd.1
  have hp1 := hd.2.1
  have hψ := hd.2.2.1
  have hterm : ∀ n, ENNReal.ofReal (p n) * ENNReal.ofReal (calE q + lam q t * dt t q) ≤
      ENNReal.ofReal (p n) * entEntropy (ψ n) +
        ENNReal.ofReal (lam q t) * (ENNReal.ofReal (p n) * eprExp false t () () (ψ n)) := by
    intro n
    rcases (hp0 n).lt_or_eq with hpos | hzero
    · have hEn := comp_energy_lt ρ p ψ hd hE n hpos
      have h1 := ((AdessoEoF.theorem_1 (ψ n) (hψ n) hEn).1 q t hq hqt ht).2
      calc ENNReal.ofReal (p n) * ENNReal.ofReal (calE q + lam q t * dt t q)
          ≤ ENNReal.ofReal (p n) * (entEntropy (ψ n) +
              ENNReal.ofReal (lam q t) * eprExp false t () () (ψ n)) := by gcongr
        _ = _ := by ring
    · rw [← hzero]; simp
  calc ENNReal.ofReal (calE q + lam q t * dt t q)
      = (∑' n, ENNReal.ofReal (p n)) * ENNReal.ofReal (calE q + lam q t * dt t q) := by
        rw [sum_p_one p hp0 hp1, one_mul]
    _ = ∑' n, ENNReal.ofReal (p n) * ENNReal.ofReal (calE q + lam q t * dt t q) :=
        ENNReal.tsum_mul_right.symm
    _ ≤ ∑' n, (ENNReal.ofReal (p n) * entEntropy (ψ n) +
          ENNReal.ofReal (lam q t) * (ENNReal.ofReal (p n) * eprExp false t () () (ψ n))) :=
        ENNReal.tsum_le_tsum hterm
    _ = ∑' n, ENNReal.ofReal (p n) * entEntropy (ψ n) +
          ENNReal.ofReal (lam q t) * ∑' n, ENNReal.ofReal (p n) * eprExp false t () () (ψ n) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]

end Part1

section Tensor

/-- The `j`-th pair of a many-pair Fock index. -/
def pr {m : ℕ} (i : Fin m) (x : BiIdx (Fin m) (Fin m)) : TwoModeIdx :=
  (fun _ => x.1 i, fun _ => x.2 i)

lemma tensorPow_apply (ρ : TwoModeIdx → TwoModeIdx → ℂ) {m : ℕ} (x y : BiIdx (Fin m) (Fin m)) :
    tensorPow ρ m x y = ∏ i, ρ (pr i x) (pr i y) := rfl

/-- Equivalence between many-pair indices and families of two-mode indices. -/
def prEquiv (m : ℕ) : BiIdx (Fin m) (Fin m) ≃ (Fin m → TwoModeIdx) where
  toFun x i := pr i x
  invFun g := (fun i => (g i).1 (), fun i => (g i).2 ())
  left_inv x := rfl
  right_inv g := by
    funext i
    rfl

lemma tsum_pi_prod {α : Type} : ∀ (m : ℕ) (g : Fin m → α → ℝ≥0∞),
    ∑' f : Fin m → α, ∏ l, g l (f l) = ∏ l, ∑' a, g l a := by
  intro m
  induction m with
  | zero =>
    intro g
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_eq_single (fun l => Fin.elim0 l)]
    intro b hb
    exact absurd (funext fun l => Fin.elim0 l) hb
  | succ m ih =>
    intro g
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun (a : α) (b : Fin m → α) => g 0 a * ∏ x : Fin m, g x.succ (b x))]
    simp_rw [ENNReal.tsum_mul_left, ih (fun l => g l.succ), ENNReal.tsum_mul_right]

lemma tsum_pr_prod {m : ℕ} (g : Fin m → TwoModeIdx → ℝ≥0∞) :
    ∑' x : BiIdx (Fin m) (Fin m), ∏ l, g l (pr l x) = ∏ l, ∑' a, g l a := by
  rw [← tsum_pi_prod m g, ← (prEquiv m).symm.tsum_eq]
  rfl

end Tensor

section TensorFacts

lemma density_diag (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (a : TwoModeIdx) :
    ρ a a = ((ρ a a).re : ℂ) ∧ 0 ≤ (ρ a a).re := by
  have h := (hρ.1 {a}).diag_nonneg (i := ⟨a, Finset.mem_singleton_self a⟩)
  simp only [Matrix.of_apply] at h
  rw [Complex.nonneg_iff] at h
  refine ⟨Complex.ext (by simp) (by simp [h.2.symm]), h.1⟩

lemma upd_unit (v w : ℕ) : Function.update (fun _ : Unit => v) () w = fun _ => w := by
  funext u; cases u; simp

lemma pr_upd1 {m : ℕ} (j l : Fin m) (z : BiIdx (Fin m) (Fin m)) (v : ℕ) :
    pr l (Function.update z.1 j v, z.2) = if l = j then ((fun _ => v), (fun _ => z.2 j)) else pr l z := by
  by_cases h : l = j
  · subst h; simp [pr]
  · simp [pr, h, Function.update_of_ne h]

lemma pr_upd2 {m : ℕ} (j l : Fin m) (z : BiIdx (Fin m) (Fin m)) (v : ℕ) :
    pr l (z.1, Function.update z.2 j v) = if l = j then ((fun _ => z.1 j), (fun _ => v)) else pr l z := by
  by_cases h : l = j
  · subst h; simp [pr]
  · simp [pr, h, Function.update_of_ne h]

lemma prod_upd {m : ℕ} (j : Fin m) (h : Fin m → TwoModeIdx → ℂ) (F : Fin m → TwoModeIdx)
    (G : TwoModeIdx) (hF : ∀ l, l ≠ j → F l = F l) :
    ∏ l, h l (if l = j then G else F l) = h j G * ∏ l ∈ Finset.univ.erase j, h l (F l) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [if_neg (Finset.ne_of_mem_erase hl)]

lemma O_prod {m : ℕ} (t : ℝ) (j : Fin m) (h : Fin m → TwoModeIdx → ℂ) (z : BiIdx (Fin m) (Fin m)) :
    eprOp false t j j (fun x => ∏ l, h l (pr l x)) z =
      eprOp false t () () (h j) (pr j z) * ∏ l ∈ Finset.univ.erase j, h l (pr l z) := by
  simp only [eprOp, Bool.false_eq_true, if_false, aA, bBdag, lowerM, raiseM]
  simp_rw [pr_upd1, pr_upd2]
  rw [prod_upd j h (fun l => pr l z) _ (fun _ _ => rfl)]
  have e1 : (pr j z).1 () = z.1 j := rfl
  have e2 : (pr j z).2 () = z.2 j := rfl
  have e3 : Function.update (pr j z).1 () ((pr j z).1 () + 1) = fun _ => z.1 j + 1 := upd_unit _ _
  have e4 : Function.update (pr j z).2 () ((pr j z).2 () - 1) = fun _ => z.2 j - 1 := upd_unit _ _
  rw [e3, e4, e1, e2]
  have h1' : (pr j z).1 = fun _ => z.1 j := rfl
  have h2' : (pr j z).2 = fun _ => z.2 j := rfl
  rw [h1', h2']
  by_cases hz : z.2 j = 0
  · simp only [hz, if_true, sub_zero]
    ring
  · simp only [hz, if_false]
    rw [prod_upd j h (fun l => pr l z) _ (fun _ _ => rfl)]
    ring

end TensorFacts

section TensorTrace

lemma trace_one (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) :
    ∑' a, ENNReal.ofReal (ρ a a).re = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => (density_diag ρ hρ a).2) hρ.2.summable,
    hρ.2.tsum_eq, ENNReal.ofReal_one]

lemma prod_split {m : ℕ} (j : Fin m) (g : Fin m → ℝ≥0∞) (A : ℝ≥0∞) (hA : g j = A) :
    ∏ l, g l = A * ∏ l ∈ Finset.univ.erase j, g l := by
  rw [← hA, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]

lemma trace_tensor (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (t : ℝ) {m : ℕ}
    (j : Fin m) : eprTrace false t j j (tensorPow ρ m) = eprTrace false t () () ρ := by
  set O₁ := eprOp false t (() : Unit) (() : Unit) with hO₁
  set W : TwoModeIdx → ℂ := fun a => O₁ (fun b => conj (O₁ (fun a' => conj (ρ b a')) a)) a with hW
  have hr := density_diag ρ hρ
  have stepA : ∀ y z : BiIdx (Fin m) (Fin m),
      eprOp false t j j (fun x => conj (tensorPow ρ m y x)) z =
        O₁ (fun a => conj (ρ (pr j y) a)) (pr j z) *
          ∏ l ∈ Finset.univ.erase j, conj (ρ (pr l y) (pr l z)) := by
    intro y z
    have : (fun x => conj (tensorPow ρ m y x)) =
        fun x => ∏ l, (fun (l : Fin m) (a : TwoModeIdx) => conj (ρ (pr l y) a)) l (pr l x) := by
      funext x; rw [tensorPow_apply, map_prod]
    rw [this]
    exact O_prod t j (fun l a => conj (ρ (pr l y) a)) z
  have stepB : ∀ z : BiIdx (Fin m) (Fin m),
      eprOp false t j j (fun y => conj (eprOp false t j j (fun x => conj (tensorPow ρ m y x)) z)) z =
        W (pr j z) * ∏ l ∈ Finset.univ.erase j, ρ (pr l z) (pr l z) := by
    intro z
    set h' : Fin m → TwoModeIdx → ℂ := fun l b =>
      if l = j then conj (O₁ (fun a => conj (ρ b a)) (pr j z)) else ρ b (pr l z) with hh'
    have : (fun y => conj (eprOp false t j j (fun x => conj (tensorPow ρ m y x)) z)) =
        fun y => ∏ l, h' l (pr l y) := by
      funext y
      rw [stepA, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [hh', if_pos rfl, Complex.conj_conj]
      congr 1
      apply Finset.prod_congr rfl
      intro l hl
      rw [if_neg (Finset.ne_of_mem_erase hl)]
    rw [this]
    refine (O_prod t j h' z).trans ?_
    congr 1
    · simp only [hh', if_pos rfl, if_true, ite_true]
      rfl
    · apply Finset.prod_congr rfl
      intro l hl
      simp only [hh', if_neg (Finset.ne_of_mem_erase hl)]
  have stepC : ∀ z : BiIdx (Fin m) (Fin m),
      (W (pr j z) * ∏ l ∈ Finset.univ.erase j, ρ (pr l z) (pr l z)).re =
        (W (pr j z)).re * ∏ l ∈ Finset.univ.erase j, (ρ (pr l z) (pr l z)).re := by
    intro z
    have : ∏ l ∈ Finset.univ.erase j, ρ (pr l z) (pr l z) =
        ((∏ l ∈ Finset.univ.erase j, (ρ (pr l z) (pr l z)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun l _ => (hr _).1
    rw [this, Complex.re_mul_ofReal]
  unfold eprTrace traceSandwich
  simp_rw [stepB, stepC]
  set g : Fin m → TwoModeIdx → ℝ≥0∞ := fun l a =>
    ENNReal.ofReal (if l = j then (W a).re else (ρ a a).re) with hg
  have hprod : ∀ z : BiIdx (Fin m) (Fin m),
      ENNReal.ofReal ((W (pr j z)).re * ∏ l ∈ Finset.univ.erase j, (ρ (pr l z) (pr l z)).re) =
        ∏ l, g l (pr l z) := by
    intro z
    rw [ENNReal.ofReal_mul' (Finset.prod_nonneg fun l _ => (hr _).2),
      ENNReal.ofReal_prod_of_nonneg (fun l _ => (hr _).2),
      prod_split j _ (ENNReal.ofReal (W (pr j z)).re) (by simp only [hg, if_pos rfl, if_true, ite_true])]
    congr 1
    apply Finset.prod_congr rfl
    intro l hl
    simp only [hg, if_neg (Finset.ne_of_mem_erase hl)]
  simp_rw [hprod]
  rw [tsum_pr_prod, prod_split j _ (∑' a, ENNReal.ofReal (W a).re) (by simp only [hg, if_pos rfl, if_true, ite_true])]
  have h1 : ∏ l ∈ Finset.univ.erase j, ∑' a, g l a = 1 := by
    apply Finset.prod_eq_one
    intro l hl
    simp only [hg, if_neg (Finset.ne_of_mem_erase hl)]
    exact trace_one ρ hρ
  rw [h1, mul_one]

lemma totalN_pr {m : ℕ} (x : BiIdx (Fin m) (Fin m)) :
    (totalN x : ℝ) = ∑ l, (totalN (pr l x) : ℝ) := by
  unfold totalN pr
  push_cast
  rw [Finset.sum_add_distrib]
  simp

lemma energy_tensor (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤)
    (m : ℕ) : energyMat (tensorPow ρ m) < ⊤ := by
  have hr := density_diag ρ hρ
  have hdiag : ∀ x : BiIdx (Fin m) (Fin m),
      (tensorPow ρ m x x).re = ∏ l, (ρ (pr l x) (pr l x)).re := by
    intro x
    rw [tensorPow_apply]
    have : ∏ l, ρ (pr l x) (pr l x) = ((∏ l, (ρ (pr l x) (pr l x)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun l _ => (hr _).1
    rw [this, Complex.ofReal_re]
  unfold energyMat
  simp_rw [hdiag, totalN_pr, Finset.sum_mul]
  have hsplit : ∀ x : BiIdx (Fin m) (Fin m),
      ENNReal.ofReal (∑ i, (totalN (pr i x) : ℝ) * ∏ l, (ρ (pr l x) (pr l x)).re) =
        ∑ i, ENNReal.ofReal ((totalN (pr i x) : ℝ) * ∏ l, (ρ (pr l x) (pr l x)).re) := by
    intro x
    exact ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun l _ => (hr _).2)
  simp_rw [hsplit]
  rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  set g : Fin m → TwoModeIdx → ℝ≥0∞ := fun l a =>
    ENNReal.ofReal ((if l = i then (totalN a : ℝ) else 1) * (ρ a a).re) with hg
  have hprod : ∀ x : BiIdx (Fin m) (Fin m),
      ENNReal.ofReal ((totalN (pr i x) : ℝ) * ∏ l, (ρ (pr l x) (pr l x)).re) = ∏ l, g l (pr l x) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ =>
      mul_nonneg (by split_ifs <;> positivity) (hr (pr l x)).2)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  simp_rw [hprod]
  rw [tsum_pr_prod, prod_split i _ (energyMat ρ) (by simp only [hg, if_pos rfl, if_true, ite_true]; rfl)]
  have h1 : ∏ l ∈ Finset.univ.erase i, ∑' a, g l a = 1 := by
    apply Finset.prod_eq_one
    intro l hl
    simp only [hg, if_neg (Finset.ne_of_mem_erase hl), one_mul]
    exact trace_one ρ hρ
  rw [h1, mul_one]
  exact hE

end TensorTrace

section Part2

lemma mdc (a b : ℝ≥0∞) (h0 : a ≠ 0) (h1 : a ≠ ⊤) : a * b / a = b :=
  ((ENNReal.eq_div_iff h0 h1).mpr rfl).symm

lemma part2_m (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ENNReal.ofReal ((m : ℝ) * (calE q + lam q t * dt t q)) ≤
      EF (tensorPow ρ m) + (m : ℝ≥0∞) * (ENNReal.ofReal (lam q t) * eprTrace false t () () ρ) := by
  unfold EF
  simp only [ENNReal.iInf_add]
  refine le_iInf fun p => le_iInf fun ψ => le_iInf fun hd => ?_
  have hp0 := hd.1
  have hp1 := hd.2.1
  have hψ := hd.2.2.1
  have hEσ := energy_tensor ρ hρ hE m
  set C := calE q + lam q t * dt t q with hC
  have hterm : ∀ n, ENNReal.ofReal (p n) * ENNReal.ofReal ((m : ℝ) * C) ≤
      ENNReal.ofReal (p n) * entEntropy (ψ n) +
        ∑ j : Fin m, ENNReal.ofReal (lam q t) * (ENNReal.ofReal (p n) * eprExp false t j j (ψ n)) := by
    intro n
    rcases (hp0 n).lt_or_eq with hpos | hzero
    · have hEn := comp_energy_lt (tensorPow ρ m) p ψ hd hEσ n hpos
      have h2 := AdessoEoF.theorem_2 m hm (ψ n) (hψ n) hEn (fun _ => q) (fun _ => t)
        (fun _ => hq) (fun _ => hqt) (fun _ => ht) (fun _ => false)
      have hsumC : ∑ _j : Fin m, (calE q + lam q t * dt t q) = (m : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsumC] at h2
      calc ENNReal.ofReal (p n) * ENNReal.ofReal ((m : ℝ) * C)
          ≤ ENNReal.ofReal (p n) * (entEntropy (ψ n) +
              ∑ j : Fin m, ENNReal.ofReal (lam q t) * eprExp false t j j (ψ n)) := by gcongr
        _ = _ := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
    · rw [← hzero]; simp
  have htr : ∀ j : Fin m, ∑' n, ENNReal.ofReal (p n) * eprExp false t j j (ψ n) =
      eprTrace false t () () ρ := by
    intro j
    rw [← trace_decomp (tensorPow ρ m) p ψ hd false t j j, trace_tensor ρ hρ t j]
  calc ENNReal.ofReal ((m : ℝ) * C)
      = (∑' n, ENNReal.ofReal (p n)) * ENNReal.ofReal ((m : ℝ) * C) := by
        rw [sum_p_one p hp0 hp1, one_mul]
    _ = ∑' n, ENNReal.ofReal (p n) * ENNReal.ofReal ((m : ℝ) * C) := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' n, (ENNReal.ofReal (p n) * entEntropy (ψ n) +
          ∑ j : Fin m, ENNReal.ofReal (lam q t) *
            (ENNReal.ofReal (p n) * eprExp false t j j (ψ n))) := ENNReal.tsum_le_tsum hterm
    _ = ∑' n, ENNReal.ofReal (p n) * entEntropy (ψ n) +
          ∑ j : Fin m, ENNReal.ofReal (lam q t) *
            ∑' n, ENNReal.ofReal (p n) * eprExp false t j j (ψ n) := by
        rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [ENNReal.tsum_mul_left]
    _ = ∑' n, ENNReal.ofReal (p n) * entEntropy (ψ n) +
          (m : ℝ≥0∞) * (ENNReal.ofReal (lam q t) * eprTrace false t () () ρ) := by
        simp_rw [htr]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma part2 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * dt t q) ≤
      ECinf ρ + ENNReal.ofReal (lam q t) * eprTrace false t () () ρ := by
  set C := calE q + lam q t * dt t q with hC
  set X := ENNReal.ofReal (lam q t) * eprTrace false t () () ρ with hX
  have hm : ∀ m : ℕ, 1 ≤ m → ENNReal.ofReal C ≤ EF (tensorPow ρ m) / m + X := by
    intro m hm1
    have h := part2_m ρ hρ hE q t hq hqt ht m hm1
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast] at h
    calc ENNReal.ofReal C = (m : ℝ≥0∞) * ENNReal.ofReal C / m := by
          rw [mdc _ _ hm0 hmt]
      _ ≤ (EF (tensorPow ρ m) + (m : ℝ≥0∞) * X) / m := by gcongr
      _ = EF (tensorPow ρ m) / m + X := by
          rw [ENNReal.add_div, mdc _ _ hm0 hmt]
  have hlim : ENNReal.ofReal C - X ≤ ECinf ρ := by
    unfold ECinf
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
    exact tsub_le_iff_right.mpr (hm m hm1)
  calc ENNReal.ofReal C ≤ ENNReal.ofReal C - X + X := le_tsub_add
    _ ≤ ECinf ρ + X := by gcongr

end Part2

end WE9

theorem solution (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        EF ρ + ENNReal.ofReal (lam q t) * eprTrace false t () () ρ ∧
      ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        ECinf ρ + ENNReal.ofReal (lam q t) * eprTrace false t () () ρ :=
  ⟨WE9.part1 ρ hE q t hq hqt ht, WE9.part2 ρ hρ hE q t hq hqt ht⟩
