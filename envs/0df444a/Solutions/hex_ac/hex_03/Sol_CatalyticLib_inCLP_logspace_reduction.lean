-- Prove2me | solution 1 for CatalyticLib.inCLP_logspace_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:44:02.03421+00:00
-- url     : https://prove2.me/submissions/f8bdf409-5b7f-484e-b320-46b120f83211

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction
import Definitions.hex_4d.hex_86.Def_CMatch_COMP
import Theorems.hex_5a.hex_7e.Thm_CatalyticLib_machine_program
import Theorems.hex_1f.hex_64.Thm_CatalyticLib_poly_program
import Theorems.hex_21.hex_a7.Thm_CatalyticLib_transducer_virtual_input

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace RedCLP


theorem poly_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial i a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem poly_bound (p : Polynomial ℕ) : ∃ d, ∀ n, p.eval n ≤ (n + 2) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, h₁⟩ := hp
    obtain ⟨d₂, h₂⟩ := hq
    refine ⟨d₁ + d₂ + 1, fun n => ?_⟩
    rw [Polynomial.eval_add]
    have a1 : (n + 2) ^ d₁ ≤ (n + 2) ^ (d₁ + d₂) := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : (n + 2) ^ d₂ ≤ (n + 2) ^ (d₁ + d₂) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := h₁ n
    have h4 := h₂ n
    have h5 : (n + 2) ^ (d₁ + d₂) * 2 ≤ (n + 2) ^ (d₁ + d₂) * (n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]
    omega
  | monomial i a =>
    refine ⟨a + i, fun n => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    have : a ≤ (n + 2) ^ a :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) a)
    exact Nat.mul_le_mul this (Nat.pow_le_pow_left (by omega) i)

theorem eval_comp_pow (p : Polynomial ℕ) (k n : ℕ) :
    (p.comp ((Polynomial.X + Polynomial.C 2) ^ k)).eval n = p.eval ((n + 2) ^ k) := by
  simp [Polynomial.eval_comp]

theorem lb_facts (m : ℕ) :
    m + 2 < 2 ^ logBudget m ∧ 2 ^ logBudget m ≤ 2 * (m + 2) ∧ logBudget m ≤ m + 2 ∧
    2 ≤ logBudget m := by
  have h1 : m + 2 < 2 ^ logBudget m := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ logBudget m ≤ 2 * (m + 2) := by
    unfold logBudget
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
    omega
  have h3 : logBudget m ≤ m + 2 := by
    have := Nat.log_lt_self 2 (show m + 2 ≠ 0 by omega)
    unfold logBudget; omega
  have h4 : 2 ≤ logBudget m := by
    have : 1 ≤ Nat.log 2 (m + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    unfold logBudget; omega
  exact ⟨h1, h2, h3, h4⟩

/-! power toolkit -/
theorem cst_le (N K : ℕ) (hN : 2 ≤ N) : K ≤ N ^ K :=
  le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hN K)

theorem le_up {N X a b : ℕ} (hN : 2 ≤ N) (hX : X ≤ N ^ a) (h : a ≤ b) : X ≤ N ^ b :=
  hX.trans (Nat.pow_le_pow_right (by omega) h)

theorem add_le {N X Y a b : ℕ} (hN : 2 ≤ N) (hX : X ≤ N ^ a) (hY : Y ≤ N ^ b) :
    X + Y ≤ N ^ (a + b + 1) := by
  have a1 : N ^ a ≤ N ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have a2 : N ^ b ≤ N ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : N ^ (a + b) * 2 ≤ N ^ (a + b) * N := Nat.mul_le_mul_left _ hN
  rw [pow_succ]
  omega

theorem mul_le {N X Y a b : ℕ} (hX : X ≤ N ^ a) (hY : Y ≤ N ^ b) :
    X * Y ≤ N ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hX hY

theorem lt_two_pow {N lb j W : ℕ} (hN : N < 2 ^ lb) (hlb : 1 ≤ lb) (hW : (j + 1) * lb ≤ W) :
    N ^ j < 2 ^ W := by
  have h1 : N ^ j ≤ (2 ^ lb) ^ j := Nat.pow_le_pow_left hN.le j
  rw [← pow_mul] at h1
  have h2 : lb * j < (j + 1) * lb := by rw [Nat.succ_mul, Nat.mul_comm lb j]; omega
  have h3 : 2 ^ (lb * j) < 2 ^ ((j + 1) * lb) := Nat.pow_lt_pow_right (by norm_num) h2
  have h4 : 2 ^ ((j + 1) * lb) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  omega

theorem lt_two_pow_of_le {N lb j W X : ℕ} (hN : N < 2 ^ lb) (hlb : 1 ≤ lb)
    (hX : X ≤ N ^ j) (hW : (j + 1) * lb ≤ W) : X < 2 ^ W :=
  lt_of_le_of_lt hX (lt_two_pow hN hlb hW)

theorem succ3_le {N m k : ℕ} (hN : 2 ≤ N) (hm : m ≤ N ^ k) : m + 3 ≤ N ^ (k + 2) := by
  have h1 : 1 ≤ N ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : 4 ≤ N ^ 2 := by nlinarith
  have h3 : N ^ k * 4 ≤ N ^ k * N ^ 2 := Nat.mul_le_mul_left _ h2
  rw [pow_add]
  omega

/-! the transducer emits at most one symbol per step -/
theorem toList_len (o : Option Bool) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem step_out (M : Machine) (x : List Bool) (c c' : Configuration M)
    (h : M.step x c = some c') : c'.output.length ≤ c.output.length + 1 := by
  unfold Machine.step at h
  split at h
  · cases h; omega
  · dsimp only at h
    split_ifs at h <;>
      (cases h; rw [List.length_append]; exact Nat.add_le_add_left (toList_len _) _)

theorem run_out_len (M : Machine) (x τ : List Bool) :
    ∀ (t : ℕ) (c : Configuration M), M.run x τ t = some c → c.output.length ≤ t := by
  intro t
  induction t with
  | zero =>
    intro c h
    change some (M.initial τ) = some c at h
    cases h
    simp [Machine.initial]
  | succ t ih =>
    intro c h
    cases hr : M.run x τ t with
    | none =>
      rw [Machine.run, hr] at h
      cases h
    | some c0 =>
      rw [Machine.run, hr] at h
      change M.step x c0 = some c at h
      have h1 := ih c0 hr
      have h2 := step_out M x c0 c h
      omega

theorem eval_len {M : Machine} {x τ out : List Bool} {S T : ℕ}
    (h : Evaluates M x τ out S T) : out.length ≤ T := by
  obtain ⟨t, ht, c, hrun, -, -, hout, -⟩ := h
  rw [← hout]
  exact le_trans (run_out_len M x τ t c hrun) ht



section Prog
variable {R : ℕ} {y : List Bool} {W : ℕ}

theorem setReg_bound (s : St R) (r0 : Fin R) (v : ℕ) (hv : v < 2 ^ W)
    (hs : ∀ r, s.reg r < 2 ^ W) : ∀ r, (setReg s r0 v).reg r < 2 ^ W := by
  intro r
  simp only [setReg, Function.update_apply]
  split
  · exact hv
  · exact hs r

theorem opBound (o : Op R) {s : St R} (hs : ∀ r, s.reg r < 2 ^ W) :
    ∀ r, (Op.sem y W o s).reg r < 2 ^ W := by
  have hp : 0 < 2 ^ W := Nat.two_pow_pos W
  cases o with
  | inc r => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | dec r => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hs r)) hs
  | clr r => exact setReg_bound _ _ _ hp hs
  | mov r t => exact setReg_bound _ _ _ (hs t) hs
  | add r t => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | sub r t => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hs r)) hs
  | shl r => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | shr r => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hs r)) hs
  | inL => exact hs
  | inR => exact hs
  | catL => exact hs
  | catR => exact hs
  | catW b => exact hs
  | emit b => exact hs

/-- Scan the virtual input from the origin, counting its length in register `r`. -/
def scanP (r : Fin R) : Prog R :=
  .seq (.op .inR) (.loop (.neg (.inSym none)) (.seq (.op (.inc r)) (.op .inR)))

theorem scan_spec (r : Fin R) (s : St R) (hr : s.reg r = 0) (hih : s.ih = 0)
    (hok : ∀ q, s.reg q < 2 ^ W) (hy : y.length + 1 < 2 ^ W) :
    Terminates y W (scanP r) s (fun s' => s'.reg r = y.length ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ (∀ q, s'.reg q < 2 ^ W) ∧
      s'.ih = y.length + 1 ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
      (1 + (y.length + 1) * 3) := by
  have hloop := Terminates.loop (x := y) (w := W) (c := .neg (.inSym none))
    (p := .seq (.op (.inc r)) (.op .inR))
    (fun s' => s'.reg r ≤ y.length ∧ s'.ih = s'.reg r + 1 ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ (∀ q, s'.reg q < 2 ^ W) ∧
      s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
    (fun s' => y.length - s'.reg r) 2
    (by
      rintro s' ⟨h1, h2, h3, h4, h5, h6, h7⟩ hc
      have hlt : s'.reg r < y.length := by
        simp only [Cond.eval, inSymAt, h2, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
          Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.getElem?_eq_none_iff] at hc
        omega
      have hmod : (s'.reg r + 1) % 2 ^ W = s'.reg r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, hmod]; omega
      · simp [Op.sem, setReg, hmod, h2, hlt]
      · intro q hq
        simp [Op.sem, setReg, Function.update_of_ne hq]
        exact h3 q hq
      · exact opBound _ (opBound _ h4)
      · simpa [Op.sem, setReg] using h5
      · simpa [Op.sem, setReg] using h6
      · simpa [Op.sem, setReg] using h7
      · simp [Op.sem, setReg, hmod]; omega)
  obtain ⟨s3, t3, he3, ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hc⟩, ht3⟩ :=
    hloop (Op.sem y W .inR s) ⟨by simp [Op.sem, hr], by simp [Op.sem, hih, hr],
      fun q _ => rfl, hok, rfl, rfl, rfl⟩
  have hfin : s3.reg r = y.length := by
    simp only [Cond.eval, inSymAt, h2, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
      Bool.not_eq_false', beq_iff_eq, List.getElem?_eq_none_iff] at hc
    omega
  refine ⟨s3, 1 + t3, .seq (.op _ _) he3, ⟨hfin, h3, h4, by rw [h2, hfin], h5, h6, h7⟩, ?_⟩
  have : (Op.sem y W Op.inR s).reg r = 0 := by simp [Op.sem, hr]
  rw [this] at ht3
  omega

/-- Bring the virtual input head back to the origin. -/
def homeP : Prog R := .loop (.neg .inOrigin) (.op .inL)

theorem home_spec (s : St R) :
    Terminates y W homeP s (fun s' => s'.reg = s.reg ∧ s'.ih = 0 ∧ s'.ch = s.ch ∧
      s'.cat = s.cat ∧ s'.out = s.out) ((s.ih + 1) * 2) := by
  have hloop := Terminates.loop (x := y) (w := W) (c := .neg .inOrigin) (p := .op .inL)
    (fun s' => s'.reg = s.reg ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out)
    (fun s' => s'.ih) 1
    (by
      rintro s' ⟨h1, h2, h3, h4⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      refine Terminates.op ⟨⟨h1, h2, h3, h4⟩, ?_⟩ le_rfl
      show s'.ih - 1 < s'.ih
      omega)
  obtain ⟨s', t, he, ⟨⟨h1, h2, h3, h4⟩, hc⟩, ht⟩ := hloop s ⟨rfl, rfl, rfl, rfl⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  exact ⟨s', t, he, ⟨h1, hc, h2, h3, h4⟩, ht⟩

end Prog

theorem init_ok {R : ℕ} (x τ : List Bool) (W : ℕ) (hxW : x.length + 2 < 2 ^ W) :
    ∀ r, (initSt x τ : St R).reg r < 2 ^ W := by
  intro r
  simp only [initSt]
  split
  · exact hxW
  · exact Nat.two_pow_pos W

theorem vrel_init (E : ℕ) (x τ : List Bool) (W : ℕ) (hxW : x.length + 2 < 2 ^ W) :
    VRel (R := 24) (E := E) x W (initSt x τ) (initSt x τ) := by
  refine ⟨fun r => ?_, ?_, rfl, rfl, rfl, fun j => ?_, Nat.zero_le _⟩
  · simp only [initSt, Fin.val_castAdd]
  · simp only [initSt, Fin.val_natAdd, Fin.val_zero]
    simp
  · simp only [initSt, Fin.val_natAdd]
    split
    · exact hxW
    · exact Nat.two_pow_pos W

/-- The virtual-level program: measure the input, compute the tape length, run `M`. -/
def virtProg (Pp Pm : Prog 24) : Prog 24 :=
  .seq (.op (.clr ⟨0, by omega⟩)) (.seq (scanP ⟨0, by omega⟩) (.seq homeP (.seq Pp
    (.seq (.op (.mov ⟨8, by omega⟩ ⟨1, by omega⟩)) Pm))))

theorem virt_spec (M : Machine) (p : Polynomial ℕ) (Pp Pm : Prog 24) (Kp Km : ℕ)
    (hPp : ∀ (x : List Bool) (W : ℕ) (s : St 24), (∀ r, s.reg r < 2 ^ W) →
      p.eval (s.reg ⟨0, by omega⟩ + 1) < 2 ^ W →
      Terminates x W Pp s (fun s' => s'.reg ⟨0 + 1, by omega⟩ = p.eval (s.reg ⟨0, by omega⟩) ∧
        (∀ r : Fin 24, (r.val < 0 + 1 ∨ 0 + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
        (∀ r, s'.reg r < 2 ^ W) ∧ s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧
        s'.out = s.out)
        (Kp * (p.eval (s.reg ⟨0, by omega⟩ + 1) + s.reg ⟨0, by omega⟩ + 2)))
    (hPm : ∀ (x τ : List Bool) (ℓ t S W : ℕ) (cfg : Configuration M), ℓ ≤ τ.length →
      M.run x (τ.take ℓ) t = some cfg → cfg.state = none → M.workBound x (τ.take ℓ) t S →
      S + 2 ≤ W → M.states + 2 ≤ 2 ^ W → ℓ + 2 ≤ 2 ^ W →
      ∀ s : St 24, (∀ r, s.reg r < 2 ^ W) → s.reg ⟨8, by omega⟩ = ℓ → s.ih = 0 → s.ch = 0 →
        s.cat = τ →
        Terminates x W Pm s (fun s' => s'.cat = cfg.catalyst ++ τ.drop ℓ ∧
          s'.out = s.out ++ cfg.output ∧ s'.ih = cfg.inputHead ∧ s'.ch = cfg.catalystHead ∧
          (∀ r : Fin 24, (r.val < 8 ∨ 8 + 8 ≤ r.val) → s'.reg r = s.reg r) ∧
          (∀ r, s'.reg r < 2 ^ W)) (Km * (t + 1)))
    (y τ : List Bool) (W S tM : ℕ) (cfg : Configuration M) (s : St 24)
    (hℓτ : p.eval y.length ≤ τ.length)
    (hrun : M.run y (τ.take (p.eval y.length)) tM = some cfg) (hst : cfg.state = none)
    (hcat : cfg.catalyst = τ.take (p.eval y.length))
    (hwb : M.workBound y (τ.take (p.eval y.length)) tM S)
    (hS : S + 2 ≤ W) (hst2 : M.states + 2 ≤ 2 ^ W) (hℓW : p.eval y.length + 2 ≤ 2 ^ W)
    (hyW : y.length + 2 < 2 ^ W) (hpW : p.eval (y.length + 1) < 2 ^ W)
    (hok : ∀ r, s.reg r < 2 ^ W) (hih : s.ih = 0) (hch : s.ch = 0) (hcat0 : s.cat = τ)
    (hout : s.out = []) :
    ∃ s' t, Exec y W (virtProg Pp Pm) s s' t ∧ s'.cat = τ ∧ s'.out = cfg.output ∧
      t ≤ 2 + (1 + (y.length + 1) * 3) + (y.length + 2) * 2 +
        Kp * (p.eval (y.length + 1) + y.length + 2) + Km * (tM + 1) := by
  have e1 : Exec y W (.op (.clr ⟨0, by omega⟩)) s (Op.sem y W (.clr ⟨0, by omega⟩) s) 1 :=
    .op _ _
  obtain ⟨s2, t2, e2, ⟨a1, a2, a3, a4, a5, a6, a7⟩, ht2⟩ :=
    scan_spec (y := y) (W := W) (⟨0, by omega⟩ : Fin 24) (Op.sem y W (.clr ⟨0, by omega⟩) s)
      (by simp [Op.sem, setReg]) hih (opBound _ hok) (by omega)
  obtain ⟨s3, t3, e3, ⟨b1, b2, b3, b4, b5⟩, ht3⟩ := home_spec (y := y) (W := W) s2
  have hr0 : s3.reg ⟨0, by omega⟩ = y.length := by rw [b1]; exact a1
  obtain ⟨s4, t4, e4, ⟨c1, c2, c3, c4, c5, c6, c7⟩, ht4⟩ :=
    hPp y W s3 (by rw [b1]; exact a3) (by rw [hr0]; exact hpW)
  rw [hr0] at c1 ht4
  have e5 : Exec y W (.op (.mov ⟨8, by omega⟩ ⟨1, by omega⟩)) s4
      (Op.sem y W (.mov ⟨8, by omega⟩ ⟨1, by omega⟩) s4) 1 := .op _ _
  have hch5 : s4.ch = 0 := by
    rw [c5, b3]; simpa [Op.sem, setReg, hch] using a5
  have hcat5 : s4.cat = τ := by
    rw [c6, b4]; simpa [Op.sem, setReg, hcat0] using a6
  have hout5 : s4.out = [] := by
    rw [c7, b5]; simpa [Op.sem, setReg, hout] using a7
  obtain ⟨s6, t6, e6, ⟨d1, d2, -, -, -, -⟩, ht6⟩ :=
    hPm y τ (p.eval y.length) tM S W cfg hℓτ hrun hst hwb hS hst2 hℓW
      (Op.sem y W (.mov ⟨8, by omega⟩ ⟨1, by omega⟩) s4) (opBound _ c3)
      (by simp [Op.sem, setReg]; exact c1)
      (by simp [Op.sem, setReg]; rw [c4, b2])
      (by simp [Op.sem, setReg]; exact hch5)
      (by simp [Op.sem, setReg]; exact hcat5)
  refine ⟨s6, 1 + (t2 + (t3 + (t4 + (1 + t6)))),
    .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 e6)))), ?_, ?_, ?_⟩
  · rw [d1, hcat, List.take_append_drop]
  · rw [d2]; simp [Op.sem, setReg, hout5]
  · have : s2.ih = y.length + 1 := a4
    rw [this] at ht3
    omega


/-! ### Width bookkeeping -/

/-- The register width multiplier. -/
def cW (c k d C st : ℕ) : ℕ := c + (k + 3) + ((k + 2) * d + 4) + (C * (k + 3) + 1) + (st + 2)

theorem width_facts (n k d C st c m pe ℓ : ℕ) (hm : m ≤ (n + 2) ^ k)
    (hpe : pe ≤ (m + 1 + 2) ^ d) (hℓ : ℓ ≤ pe) :
    c * logBudget n ≤ cW c k d C st * logBudget n ∧
    n + 2 < 2 ^ (cW c k d C st * logBudget n) ∧
    m + 2 < 2 ^ (cW c k d C st * logBudget n) ∧
    pe < 2 ^ (cW c k d C st * logBudget n) ∧
    ℓ + 2 ≤ 2 ^ (cW c k d C st * logBudget n) ∧
    C * logBudget m + 2 ≤ cW c k d C st * logBudget n ∧
    st + 2 ≤ 2 ^ (cW c k d C st * logBudget n) := by
  obtain ⟨hN1, hN2, hN3, hN4⟩ := lb_facts n
  have hN : 2 ≤ n + 2 := by omega
  have hlb1 : 1 ≤ logBudget n := by omega
  have hm3 : m + 3 ≤ (n + 2) ^ (k + 2) := succ3_le hN hm
  have hpe' : pe ≤ (n + 2) ^ ((k + 2) * d) := by
    rw [pow_mul]
    exact hpe.trans (Nat.pow_le_pow_left (by omega) d)
  have hℓ2 : ℓ + 2 ≤ (n + 2) ^ ((k + 2) * d + 2 + 1) :=
    add_le hN (hℓ.trans hpe') (cst_le (n + 2) 2 hN)
  have key : ∀ X j, X ≤ (n + 2) ^ j → j + 1 ≤ cW c k d C st →
      X < 2 ^ (cW c k d C st * logBudget n) := by
    intro X j hX hj
    exact lt_two_pow_of_le hN1 hlb1 hX (Nat.mul_le_mul_right _ hj)
  refine ⟨Nat.mul_le_mul_right _ (by unfold cW; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact key (n + 2) 1 (by simp) (by unfold cW; omega)
  · exact key (m + 2) (k + 2) (by omega) (by unfold cW; omega)
  · exact key pe ((k + 2) * d) hpe' (by unfold cW; omega)
  · exact (key (ℓ + 2) ((k + 2) * d + 2 + 1) hℓ2 (by unfold cW; omega)).le
  · have h1 : m + 2 < 2 ^ ((k + 3) * logBudget n) :=
      lt_two_pow_of_le hN1 hlb1 (show m + 2 ≤ (n + 2) ^ (k + 2) by omega)
        (Nat.le_of_eq (by ring))
    have h2 : Nat.log 2 (m + 2) < (k + 3) * logBudget n :=
      Nat.log_lt_of_lt_pow (by omega) h1
    have h3 : logBudget m ≤ (k + 3) * logBudget n := by
      have : logBudget m = Nat.log 2 (m + 2) + 1 := rfl
      omega
    have h4 : C * logBudget m ≤ C * (k + 3) * logBudget n := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h3
    have h5 : (C * (k + 3) + 1) * logBudget n ≤ cW c k d C st * logBudget n :=
      Nat.mul_le_mul_right _ (by unfold cW; omega)
    have h6 : (C * (k + 3) + 1) * logBudget n = C * (k + 3) * logBudget n + logBudget n := by
      ring
    omega
  · have h1 : st + 2 < 2 ^ (st + 2) := Nat.lt_two_pow_self
    have h2 : st + 2 ≤ cW c k d C st * logBudget n := by
      have : st + 2 ≤ cW c k d C st := by unfold cW; omega
      exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-! ### Time bookkeeping -/

/-- The exponent of the polynomial time bound. -/
def kT (k d C kB Kp Km q A : ℕ) : ℕ :=
  A + q + (3 * k + (k + 2) * d + (k + 2) * kB + Kp + Km + C + 23) + 5

theorem time_facts (n k d C kB Kp Km q A m pe tM tQ t' t'' : ℕ)
    (hm : m ≤ (n + 2) ^ k) (hpe : pe ≤ (n + 2) ^ ((k + 2) * d)) (htM : tM ≤ C * (m + 2) ^ kB)
    (htQ : tQ ≤ 2 + (1 + (m + 1) * 3) + (m + 2) * 2 + Kp * (pe + m + 2) + Km * (tM + 1))
    (ht' : t' ≤ (n + 2) ^ q * (tQ + 1))
    (ht'' : t'' ≤ A * (logBudget n + 1) * (t' + n + 2)) :
    t'' ≤ (n + 2) ^ kT k d C kB Kp Km q A := by
  obtain ⟨-, -, hN3, -⟩ := lb_facts n
  have hN : 2 ≤ n + 2 := by omega
  have h0 : m + 3 ≤ (n + 2) ^ (k + 2) := succ3_le hN hm
  have one : 1 ≤ (n + 2) ^ 0 := by simp
  have e1 : 1 + (m + 1) * 3 ≤ (n + 2) ^ (k + 6) :=
    le_up hN (add_le hN one (mul_le (show m + 1 ≤ (n + 2) ^ (k + 2) by omega)
      (cst_le (n + 2) 3 hN))) (by omega)
  have e2 : 2 + (1 + (m + 1) * 3) ≤ (n + 2) ^ (k + 9) :=
    le_up hN (add_le hN (cst_le (n + 2) 2 hN) e1) (by omega)
  have e3 : (m + 2) * 2 ≤ (n + 2) ^ (k + 2 + 2) :=
    mul_le (show m + 2 ≤ (n + 2) ^ (k + 2) by omega) (cst_le (n + 2) 2 hN)
  have e4 : 2 + (1 + (m + 1) * 3) + (m + 2) * 2 ≤ (n + 2) ^ (2 * k + 14) :=
    le_up hN (add_le hN e2 e3) (by omega)
  have e5 : pe + m + 2 ≤ (n + 2) ^ ((k + 2) * d + k + 6) :=
    le_up hN (add_le hN (add_le hN hpe (show m ≤ (n + 2) ^ (k + 2) by omega))
      (cst_le (n + 2) 2 hN)) (by omega)
  have e6 : Kp * (pe + m + 2) ≤ (n + 2) ^ (Kp + ((k + 2) * d + k + 6)) :=
    mul_le (cst_le (n + 2) Kp hN) e5
  have e7 := add_le hN e4 e6
  have e8 : tM ≤ (n + 2) ^ (C + (k + 2) * kB) :=
    htM.trans (mul_le (cst_le (n + 2) C hN)
      (by rw [pow_mul]; exact Nat.pow_le_pow_left (show m + 2 ≤ (n + 2) ^ (k + 2) by omega) kB))
  have e9 : tM + 1 ≤ (n + 2) ^ (C + (k + 2) * kB + 1) := le_up hN (add_le hN e8 one) (by omega)
  have e10 : Km * (tM + 1) ≤ (n + 2) ^ (Km + (C + (k + 2) * kB + 1)) :=
    mul_le (cst_le (n + 2) Km hN) e9
  have e11 : tQ ≤ (n + 2) ^ (3 * k + (k + 2) * d + (k + 2) * kB + Kp + Km + C + 23) :=
    htQ.trans (le_up hN (add_le hN e7 e10) (by omega))
  have e12 : tQ + 1 ≤ (n + 2) ^ (3 * k + (k + 2) * d + (k + 2) * kB + Kp + Km + C + 23 + 1) :=
    le_up hN (add_le hN e11 one) (by omega)
  have e13 : t' ≤ (n + 2) ^ (q + (3 * k + (k + 2) * d + (k + 2) * kB + Kp + Km + C + 23 + 1)) :=
    ht'.trans (mul_le le_rfl e12)
  have e14 := add_le hN e13 (show n + 2 ≤ (n + 2) ^ 1 by simp)
  have e15 : logBudget n + 1 ≤ (n + 2) ^ 2 := by nlinarith
  have e16 : A * (logBudget n + 1) ≤ (n + 2) ^ (A + 2) := mul_le (cst_le (n + 2) A hN) e15
  have e17 : t'' ≤ A * (logBudget n + 1) * (t' + (n + 2)) := by
    rw [← Nat.add_assoc]; exact ht''
  exact le_up hN (e17.trans (mul_le e16 e14)) (by unfold kT; omega)

end RedCLP

open RedCLP in
theorem solution (D D' : List Bool → Prop)
    (Rel : List Bool → List Bool → Prop) (f : List Bool → List Bool)
    (hf : CatalyticLib.LogspaceComputable f) (hD : ∀ x, D' x → D (f x))
    (hB : CatalyticMatching.General.InCLP D Rel) :
    CatalyticMatching.General.InCLP D' (fun x out => Rel (f x) out) := by
  obtain ⟨U, k, hU⟩ := hf
  obtain ⟨M, C, kB, p, hC, hB⟩ := hB
  obtain ⟨Pp, Kp, hPp⟩ := CatalyticLib.poly_program p 24 0 (by norm_num)
  obtain ⟨Pm, Km, hPm⟩ := CatalyticLib.machine_program M 24 8 (by norm_num)
  obtain ⟨E, c, q, P', hP'⟩ := CatalyticLib.transducer_virtual_input U k 24 (virtProg Pp Pm)
  obtain ⟨d, hd⟩ := poly_bound p
  obtain ⟨M', A, B, hM'⟩ := CatalyticMatching.Impl.compileCorrect (24 + (E + 2))
    (cW c k d C M.states) (by omega) (by unfold cW; omega) P'
  refine ⟨M', B + 1, kT k d C kB Kp Km q A, p.comp ((Polynomial.X + Polynomial.C 2) ^ k),
    by omega, ?_⟩
  intro x hx τ hτ
  rw [eval_comp_pow] at hτ
  have hm : (f x).length ≤ (x.length + 2) ^ k := eval_len (hU x)
  have hℓτ : p.eval (f x).length ≤ τ.length := by rw [hτ]; exact poly_mono p hm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := width_facts x.length k d C M.states c (f x).length
    (p.eval ((f x).length + 1)) (p.eval (f x).length) hm (hd _) (poly_mono p (by omega))
  obtain ⟨tM, htM, cfg, hrun, hst, hcat, hRel, hwb⟩ := hB (f x) (hD x hx)
    (τ.take (p.eval (f x).length)) (by rw [List.length_take]; omega)
  obtain ⟨s', t, hex, hcat', hout', ht⟩ := virt_spec M p Pp Pm Kp Km hPp hPm (f x) τ
    (cW c k d C M.states * logBudget x.length) (C * logBudget (f x).length) tM cfg
    (initSt x τ) hℓτ hrun hst hcat hwb w6 w7 w5 w3 w4
    (init_ok x τ _ w2) rfl rfl rfl rfl
  obtain ⟨ŝ', t', hex', hV', ht'⟩ := hP' x (f x) (hU x) _ w1 (initSt x τ) s' t (initSt x τ)
    (vrel_init E x τ _ w2) (Nat.zero_le _) hex
  obtain ⟨t'', ht'', ⟨cfg', hrun', hst', hcc', hco'⟩, hwb'⟩ := hM' x τ ŝ' t' hex'
  refine ⟨t'', ?_, cfg', hrun', hst', ?_, ?_, ?_⟩
  · have hpe : p.eval ((f x).length + 1) ≤ (x.length + 2) ^ ((k + 2) * d) := by
      rw [pow_mul]
      exact (hd _).trans (Nat.pow_le_pow_left (succ3_le (by omega) hm) d)
    have := time_facts x.length k d C kB Kp Km q A (f x).length _ tM t t' t'' hm hpe htM ht
      ht' ht''
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  · rw [hcc', hV'.cat, hcat']
  · show Rel (f x) cfg'.output
    rw [hco', hV'.out, hout']; exact hRel
  · intro s hs cf hcf
    exact lt_of_lt_of_le (hwb' s hs cf hcf) (Nat.mul_le_mul_right _ (by omega))
