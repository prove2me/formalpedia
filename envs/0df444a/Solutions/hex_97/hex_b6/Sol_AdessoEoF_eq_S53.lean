-- Prove2me | solution 1 for AdessoEoF.eq_S53
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:07:32.812057+00:00
-- url     : https://prove2.me/submissions/7900a5b0-9222-453f-910b-137e3282e7ca
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Theorems.hex_a2.hex_b7.Thm_AdessoEoF_theorem_S4

open scoped ENNReal ComplexConjugate

open AdessoEoF

namespace W53

/-! ## Scalars -/

lemma calE_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    calE q = -Real.log (1 - q ^ 2) - 2 * q ^ 2 * Real.log q / (1 - q ^ 2) := by
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have hy : 0 < q ^ 2 / (1 - q ^ 2) := by positivity
  have hy1 : q ^ 2 / (1 - q ^ 2) + 1 = 1 / (1 - q ^ 2) := by field_simp; ring
  unfold calE gFun Real.negMulLog
  rw [hy1, Real.log_div (by positivity) h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_one,
    Real.log_pow]
  field_simp
  ring

lemma lam_pos (q t : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1) : 0 < lam q t := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have hl : Real.log q < 0 := Real.log_neg hq0 hq1
  have h1 : 0 < t - q := by linarith
  have h2 : 0 < 1 - t * q := by nlinarith
  unfold lam
  apply div_pos
  · nlinarith
  · positivity

lemma key_identity (q t : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    -Real.log (1 - q ^ 2) - lam q t * t * q + lam q t = calE q + lam q t * dt t q := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have h2 : 0 < t - q := by linarith
  have h3 : 0 < 1 - t * q := by nlinarith
  have h3' : 1 - q * t ≠ 0 := by intro h; nlinarith
  rw [calE_eq q hq0 hq1]
  unfold lam dt
  field_simp
  ring

/-- Uniqueness of the positive root of `κ cosh w − w = c` when `κ ≤ c`. -/
lemma root_lt (κ c w1 w2 : ℝ) (hκ : 0 < κ) (h0 : κ ≤ c) (hw1 : 0 < w1) (h12 : w1 < w2)
    (hr2 : κ * Real.cosh w2 - w2 = c) : κ * Real.cosh w1 - w1 < c := by
  have hw2 : 0 < w2 := lt_trans hw1 h12
  set a := (w2 - w1) / w2 with ha
  set b := w1 / w2 with hb
  have ha0 : 0 < a := div_pos (by linarith) hw2
  have hb0 : 0 < b := div_pos hw1 hw2
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hw1e : w1 = a * 0 + b * w2 := by rw [hb]; field_simp; ring
  have hw1b : w1 = b * w2 := by rw [hw1e]; ring
  have e1 : Real.exp w1 < a * Real.exp 0 + b * Real.exp w2 := by
    have := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ w2) (ne_of_lt hw2) ha0 hb0 hab
    rw [hw1b]
    simpa [smul_eq_mul] using this
  have e2 : Real.exp (-w1) ≤ a * Real.exp 0 + b * Real.exp (-w2) := by
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-w2)) ha0.le hb0.le hab
    have hh : a • (0 : ℝ) + b • (-w2) = -w1 := by rw [hw1e]; simp [smul_eq_mul]
    rw [hh] at this
    simpa [smul_eq_mul] using this
  have hc : Real.cosh w1 < a * 1 + b * Real.cosh w2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    rw [Real.exp_zero] at e1 e2
    linarith
  have : κ * Real.cosh w1 < κ * (a * 1 + b * Real.cosh w2) := mul_lt_mul_of_pos_left hc hκ
  have hc2 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  have hw1' : w1 = b * w2 := by rw [hw1e]; ring
  nlinarith [mul_le_mul_of_nonneg_left h0 ha0.le]

lemma calibW_eq (α β κ w0 : ℝ) (hκ : 0 < κ) (hw0 : 0 < w0)
    (hroot : κ * Real.cosh w0 - w0 = (α + β) / 2) (h0 : κ ≤ (α + β) / 2) :
    calibW α β κ = w0 := by
  have hex : ∃ w : ℝ, 0 < w ∧ κ * Real.cosh w - w = (α + β) / 2 := ⟨w0, hw0, hroot⟩
  unfold calibW
  rw [dif_pos hex]
  obtain ⟨hw, hwr⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose w0 with h | h | h
  · exact absurd hwr (ne_of_lt (root_lt κ _ _ _ hκ h0 hw h hroot))
  · exact h
  · exact absurd hroot (ne_of_lt (root_lt κ _ _ _ hκ h0 hw0 h hwr))

/-- The calibration for `κ = λ t`, `α + β = λ (t² + 1)`. -/
lemma calib_lam (q t α β : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1)
    (hab : α + β = lam q t * (t ^ 2 + 1)) :
    calibW α β (lam q t * t) = -Real.log q := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have hl := lam_pos q t hq0 hqt ht
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have h2 : 0 < t - q := by linarith
  have h3 : 0 < 1 - t * q := by nlinarith
  have h3' : 1 - t * q ≠ 0 := h3.ne'
  have h2' : t - q ≠ 0 := h2.ne'
  have h3'' : 1 - q * t ≠ 0 := by intro h; nlinarith
  have hL : lam q t * ((t - q) * (1 - t * q)) = -2 * q * Real.log q := by
    unfold lam; field_simp
  apply calibW_eq α β _ _ (mul_pos hl (by linarith)) (by linarith)
  · rw [hab, Real.cosh_eq, neg_neg, Real.exp_log hq0, Real.exp_neg, Real.exp_log hq0]
    have key : lam q t * t * ((q + q⁻¹) / 2) - lam q t * (t ^ 2 + 1) / 2 =
        lam q t * ((t - q) * (1 - t * q)) / (2 * q) := by
      field_simp; ring
    rw [hL] at key
    have k2 : -2 * q * Real.log q / (2 * q) = -Real.log q := by field_simp
    linarith
  · rw [hab]
    nlinarith [sq_nonneg (1 - t)]

/-! ## Fock-space identities -/

section Fock

variable {m : ℕ}

/-- `x ↦ x + e_j` on Alice's side. -/
def shA (j : Fin m) (x : BiIdx (Fin m) (Fin m)) : BiIdx (Fin m) (Fin m) :=
  (Function.update x.1 j (x.1 j + 1), x.2)

/-- `x ↦ x + e_j` on Bob's side. -/
def shB (j : Fin m) (x : BiIdx (Fin m) (Fin m)) : BiIdx (Fin m) (Fin m) :=
  (x.1, Function.update x.2 j (x.2 j + 1))

lemma shA_inj (j : Fin m) : Function.Injective (shA j) := by
  intro x y h
  simp only [shA, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hj : x.1 j = y.1 j := by
    have := congrFun h1 j
    simp only [Function.update_self] at this
    omega
  refine Prod.ext (funext fun r => ?_) h2
  by_cases hr : r = j
  · subst hr; exact hj
  · have := congrFun h1 r
    simpa [Function.update_of_ne hr] using this

lemma shB_inj (j : Fin m) : Function.Injective (shB j) := by
  intro x y h
  simp only [shB, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hj : x.2 j = y.2 j := by
    have := congrFun h2 j
    simp only [Function.update_self] at this
    omega
  refine Prod.ext h1 (funext fun r => ?_)
  by_cases hr : r = j
  · subst hr; exact hj
  · have := congrFun h2 r
    simpa [Function.update_of_ne hr] using this

lemma shA_range (j : Fin m) (y : BiIdx (Fin m) (Fin m)) (hy : y.1 j ≠ 0) :
    y ∈ Set.range (shA j) := by
  refine ⟨(Function.update y.1 j (y.1 j - 1), y.2), ?_⟩
  simp only [shA, Function.update_self, Function.update_idem]
  refine Prod.ext ?_ rfl
  simp only
  rw [show y.1 j - 1 + 1 = y.1 j by omega, Function.update_eq_self]

lemma shB_range (j : Fin m) (y : BiIdx (Fin m) (Fin m)) (hy : y.2 j ≠ 0) :
    y ∈ Set.range (shB j) := by
  refine ⟨(y.1, Function.update y.2 j (y.2 j - 1)), ?_⟩
  simp only [shB, Function.update_self, Function.update_idem]
  refine Prod.ext rfl ?_
  simp only
  rw [show y.2 j - 1 + 1 = y.2 j by omega, Function.update_eq_self]

lemma sh_comm (j : Fin m) (y : BiIdx (Fin m) (Fin m)) : shB j (shA j y) = shA j (shB j y) := rfl

variable (ψ : BiIdx (Fin m) (Fin m) → ℂ)

lemma aA_apply (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    aA j ψ x = (Real.sqrt ((x.1 j : ℝ) + 1) : ℂ) * ψ (shA j x) := rfl

lemma bB_apply (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    bB j ψ x = (Real.sqrt ((x.2 j : ℝ) + 1) : ℂ) * ψ (shB j x) := rfl

lemma aAdag_zero (j : Fin m) (x : BiIdx (Fin m) (Fin m)) (hx : x.1 j = 0) : aAdag j ψ x = 0 := by
  simp [aAdag, raiseM, hx]

lemma bBdag_zero (j : Fin m) (x : BiIdx (Fin m) (Fin m)) (hx : x.2 j = 0) : bBdag j ψ x = 0 := by
  simp [bBdag, raiseM, hx]

lemma aAdag_shA (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    aAdag j ψ (shA j y) = (Real.sqrt ((y.1 j : ℝ) + 1) : ℂ) * ψ y := by
  simp only [aAdag, raiseM, shA, Function.update_self, Function.update_idem,
    Nat.add_sub_cancel, Function.update_eq_self, Nat.add_one_ne_zero, if_false]
  push_cast
  rfl

lemma bBdag_shB (j : Fin m) (y : BiIdx (Fin m) (Fin m)) :
    bBdag j ψ (shB j y) = (Real.sqrt ((y.2 j : ℝ) + 1) : ℂ) * ψ y := by
  simp only [bBdag, raiseM, shB, Function.update_self, Function.update_idem,
    Nat.add_sub_cancel, Function.update_eq_self, Nat.add_one_ne_zero, if_false]
  push_cast
  rfl

lemma norm_sqrt_mul_sq (a : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    ‖(Real.sqrt a : ℂ) * z‖ ^ 2 = a * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow,
    Real.sq_sqrt ha]

end Fock

section Sums

variable {m : ℕ} (ψ : BiIdx (Fin m) (Fin m) → ℂ)

/-- `⟨N_{A_j}⟩`. -/
noncomputable def NA (j : Fin m) : ℝ := ∑' x, (x.1 j : ℝ) * ‖ψ x‖ ^ 2

/-- `⟨N_{B_j}⟩`. -/
noncomputable def NB (j : Fin m) : ℝ := ∑' x, (x.2 j : ℝ) * ‖ψ x‖ ^ 2

/-- `⟨ψ, a_j b_j ψ⟩`. -/
noncomputable def Sab (j : Fin m) : ℂ := ∑' y, conj (ψ y) * aA j (bB j ψ) y

lemma summ_N (hE : energyVec ψ < ⊤) : Summable (fun x => (totalN x : ℝ) * ‖ψ x‖ ^ 2) := by
  have h := ENNReal.summable_toReal hE.ne
  refine h.congr fun x => ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma summ_A1 (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x : BiIdx (Fin m) (Fin m) => (x.1 j : ℝ) * ‖ψ x‖ ^ 2) := by
  refine (summ_N ψ hE).of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
  gcongr
  have : x.1 j ≤ totalN x := by
    unfold totalN
    exact le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (x.1 i)) (Finset.mem_univ j))
      (Nat.le_add_right _ _)
  exact_mod_cast this

lemma summ_B1 (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x : BiIdx (Fin m) (Fin m) => (x.2 j : ℝ) * ‖ψ x‖ ^ 2) := by
  refine (summ_N ψ hE).of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
  gcongr
  have : x.2 j ≤ totalN x := by
    unfold totalN
    exact le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (x.2 i)) (Finset.mem_univ j))
      (Nat.le_add_left _ _)
  exact_mod_cast this

lemma aA_sq (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    ‖aA j ψ x‖ ^ 2 = ((shA j x).1 j : ℝ) * ‖ψ (shA j x)‖ ^ 2 := by
  rw [aA_apply, norm_sqrt_mul_sq _ (by positivity)]
  simp [shA]

lemma bB_sq (j : Fin m) (x : BiIdx (Fin m) (Fin m)) :
    ‖bB j ψ x‖ ^ 2 = ((shB j x).2 j : ℝ) * ‖ψ (shB j x)‖ ^ 2 := by
  rw [bB_apply, norm_sqrt_mul_sq _ (by positivity)]
  simp [shB]

lemma summ_aA (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x => ‖aA j ψ x‖ ^ 2) := by
  have := (summ_A1 ψ hE j).comp_injective (shA_inj j)
  refine this.congr fun x => ?_
  rw [aA_sq]; rfl

lemma summ_bB (hE : energyVec ψ < ⊤) (j : Fin m) :
    Summable (fun x => ‖bB j ψ x‖ ^ 2) := by
  have := (summ_B1 ψ hE j).comp_injective (shB_inj j)
  refine this.congr fun x => ?_
  rw [bB_sq]; rfl

lemma tsum_aA (j : Fin m) : ∑' x, ‖aA j ψ x‖ ^ 2 = NA ψ j := by
  simp_rw [aA_sq]
  unfold NA
  apply (shA_inj j).tsum_eq (f := fun y : BiIdx (Fin m) (Fin m) => (y.1 j : ℝ) * ‖ψ y‖ ^ 2)
  intro y hy
  apply shA_range
  intro h0
  apply hy
  simp [h0]

lemma tsum_bB (j : Fin m) : ∑' x, ‖bB j ψ x‖ ^ 2 = NB ψ j := by
  simp_rw [bB_sq]
  unfold NB
  apply (shB_inj j).tsum_eq (f := fun y : BiIdx (Fin m) (Fin m) => (y.2 j : ℝ) * ‖ψ y‖ ^ 2)
  intro y hy
  apply shB_range
  intro h0
  apply hy
  simp [h0]

lemma Texp_eq (α β κ : Fin m → ℝ) :
    Texp α β κ ψ = ∑ j, (α j * NA ψ j + β j * NB ψ j - 2 * κ j * (Sab ψ j).re) := by
  unfold Texp
  simp_rw [tsum_aA, tsum_bB]
  rfl

end Sums

section Diag

variable (z : ℕ → ℝ)

/-- The diagonal Fock index `|n, n⟩` of one mode pair. -/
def dg (n : ℕ) : BiIdx (Fin 1) (Fin 1) := (fun _ => n, fun _ => n)

lemma dg_inj : Function.Injective dg := by
  intro a b h
  have := congrFun (congrArg Prod.fst h) 0
  simpa [dg] using this

/-- `ψ_z = ∑ₙ zₙ |n, n⟩`. -/
noncomputable def psiz : BiIdx (Fin 1) (Fin 1) → ℂ :=
  fun x => if x.1 0 = x.2 0 then (z (x.1 0) : ℂ) else 0

lemma psiz_dg (n : ℕ) : psiz z (dg n) = z n := by simp [psiz, dg]

lemma fin1_fun (f : Fin 1 → ℕ) : f = fun _ => f 0 := by
  funext i; fin_cases i; rfl

lemma psiz_supp (x : BiIdx (Fin 1) (Fin 1)) (h : psiz z x ≠ 0) : x ∈ Set.range dg := by
  unfold psiz at h
  split_ifs at h with h0
  · refine ⟨x.1 0, ?_⟩
    simp only [dg]
    refine Prod.ext ?_ ?_
    · exact (fin1_fun x.1).symm
    · simp only
      rw [h0]; exact (fin1_fun x.2).symm
  · exact absurd rfl h

lemma psiz_unit (hz : HasSum (fun n => z n ^ 2) 1) : IsUnitVec (psiz z) := by
  unfold IsUnitVec
  rw [← dg_inj.hasSum_iff (f := fun x => ‖psiz z x‖ ^ 2)]
  · convert hz using 1
    funext n
    simp [Function.comp, psiz_dg, Complex.norm_real, sq_abs]
  · intro x hx
    by_contra h
    apply hx
    apply psiz_supp z x
    intro h0; apply h; simp [h0]

lemma tsum_dg {f : BiIdx (Fin 1) (Fin 1) → ℝ≥0∞} (hf : ∀ x, psiz z x = 0 → f x = 0) :
    ∑' x, f x = ∑' n, f (dg n) := by
  rw [dg_inj.tsum_eq]
  intro x hx
  apply psiz_supp z x
  intro h0; exact hx (hf x h0)

lemma tsum_dg_real {f : BiIdx (Fin 1) (Fin 1) → ℝ} (hf : ∀ x, psiz z x = 0 → f x = 0) :
    ∑' x, f x = ∑' n, f (dg n) := by
  rw [dg_inj.tsum_eq]
  intro x hx
  apply psiz_supp z x
  intro h0; exact hx (hf x h0)

lemma tsum_dg_cplx {f : BiIdx (Fin 1) (Fin 1) → ℂ} (hf : ∀ x, psiz z x = 0 → f x = 0) :
    ∑' x, f x = ∑' n, f (dg n) := by
  rw [dg_inj.tsum_eq]
  intro x hx
  apply psiz_supp z x
  intro h0; exact hx (hf x h0)

lemma psiz_energy (hN : Summable (fun n : ℕ => (n : ℝ) * z n ^ 2)) : energyVec (psiz z) < ⊤ := by
  unfold energyVec
  rw [tsum_dg z (fun x h0 => by simp [h0])]
  have e : ∀ n, ENNReal.ofReal ((totalN (dg n) : ℝ) * ‖psiz z (dg n)‖ ^ 2) =
      ENNReal.ofReal (2 * ((n : ℝ) * z n ^ 2)) := by
    intro n
    congr 1
    rw [psiz_dg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [totalN, dg]
    ring
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hN.mul_left 2)]
  exact ENNReal.ofReal_lt_top

lemma NA_psiz : NA (psiz z) 0 = ∑' n : ℕ, (n : ℝ) * z n ^ 2 := by
  unfold NA
  rw [tsum_dg_real z (fun x h0 => by simp [h0])]
  congr 1; funext n
  rw [psiz_dg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [dg]

lemma NB_psiz : NB (psiz z) 0 = ∑' n : ℕ, (n : ℝ) * z n ^ 2 := by
  unfold NB
  rw [tsum_dg_real z (fun x h0 => by simp [h0])]
  congr 1; funext n
  rw [psiz_dg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [dg]

lemma shBA_dg (n : ℕ) : shB 0 (shA 0 (dg n)) = dg (n + 1) := by
  simp only [shA, shB, dg]
  refine Prod.ext ?_ ?_
  · funext i; fin_cases i; simp
  · funext i; fin_cases i; simp

lemma Sab_psiz : (Sab (psiz z) 0).re = ∑' n : ℕ, ((n : ℝ) + 1) * z n * z (n + 1) := by
  unfold Sab
  rw [tsum_dg_cplx z (fun x h0 => by simp [h0])]
  have e : ∀ n, conj (psiz z (dg n)) * aA 0 (bB 0 (psiz z)) (dg n) =
      ((((n : ℝ) + 1) * z n * z (n + 1) : ℝ) : ℂ) := by
    intro n
    rw [aA_apply, bB_apply, shBA_dg, psiz_dg, psiz_dg]
    have h1 : ((dg n).1 0 : ℝ) = n := by simp [dg]
    have h2 : ((shA 0 (dg n)).2 0 : ℝ) = n := by simp [shA, dg]
    rw [h1, h2, Complex.conj_ofReal]
    have h3 : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = ((n : ℝ) + 1 : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast at h3 ⊢
    linear_combination (z n : ℂ) * (z (n + 1) : ℂ) * h3
  simp_rw [e]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

end Diag

section Entropy

variable (z : ℕ → ℝ)

def eA (n : ℕ) : Fin 1 → ℕ := fun _ => n

lemma rhoA_eq (a a' : Fin 1 → ℕ) :
    ptraceB (pureMat (psiz z)) a a' = if a = a' then ((z (a 0) ^ 2 : ℝ) : ℂ) else 0 := by
  unfold ptraceB pureMat
  rw [tsum_eq_single (eA (a 0))]
  · by_cases h : a = a'
    · subst h
      simp [psiz, eA, Complex.conj_ofReal]
      ring
    · rw [if_neg h]
      have h0 : a' 0 ≠ a 0 := by
        intro e; apply h
        rw [fin1_fun a, fin1_fun a', e]
      simp [psiz, eA, h0]
  · intro b hb
    have h0 : ¬ a 0 = b 0 := by
      intro e; apply hb
      rw [fin1_fun b, ← e]; rfl
    simp [psiz, h0]

lemma spec_exists : ∃ (lam : ℕ → ℝ) (u : ℕ → (Fin 1 → ℕ) → ℂ),
    IsSpectral (ptraceB (pureMat (psiz z))) lam u := by
  refine ⟨fun l => z l ^ 2, fun l a => if a = eA l then 1 else 0, fun l => sq_nonneg _, ?_, ?_⟩
  · intro l l' _ _
    by_cases h : l = l'
    · subst h
      rw [if_pos rfl]
      convert hasSum_single (eA l) (f := fun a : Fin 1 → ℕ =>
        conj (if a = eA l then (1 : ℂ) else 0) * (if a = eA l then 1 else 0)) ?_ using 1
      · simp
      · intro b hb; simp [hb]
    · rw [if_neg h]
      convert hasSum_zero using 1
      funext a
      have hne : eA l ≠ eA l' := by
        intro e; apply h
        have := congrFun e 0
        simpa [eA] using this
      by_cases ha : a = eA l
      · simp [ha, hne]
      · simp [ha]
  · intro a a'
    rw [rhoA_eq]
    convert hasSum_single (a 0) (f := fun l => ((z l ^ 2 : ℝ) : ℂ) *
      (if a = eA l then (1 : ℂ) else 0) * conj (if a' = eA l then (1 : ℂ) else 0)) ?_ using 1
    · have ha : a = eA (a 0) := fin1_fun a
      by_cases h : a = a'
      · subst h; rw [if_pos rfl]; simp [← ha]
      · rw [if_neg h]
        have : ¬ a' = eA (a 0) := by rw [← ha]; exact fun e => h e.symm
        simp [this]
    · intro l hl
      have : ¬ a = eA l := by
        intro e; apply hl; rw [e]; rfl
      simp [this]

lemma bessel (μ : ℕ → ℝ) (v : ℕ → (Fin 1 → ℕ) → ℂ) (hon : IsOrthonormalOn μ v) (a : Fin 1 → ℕ)
    (L : Finset ℕ) (hL : ∀ l ∈ L, μ l ≠ 0) : ∑ l ∈ L, ‖v l a‖ ^ 2 ≤ 1 := by
  set c : ℕ → ℂ := fun l => v l a with hc
  set e : (Fin 1 → ℕ) → ℂ := fun a' => if a' = a then 1 else 0 with he
  set g : (Fin 1 → ℕ) → ℂ := fun a' => ∑ l ∈ L, conj (c l) * v l a' with hg
  have h1 : HasSum (fun a' => conj (e a') * e a') 1 := by
    convert hasSum_single a (f := fun a' => conj (e a') * e a') ?_ using 1
    · simp [he]
    · intro b hb; simp [he, hb]
  have h2 : HasSum (fun a' => conj (e a') * g a') (g a) := by
    convert hasSum_single a (f := fun a' => conj (e a') * g a') ?_ using 1
    · simp [he]
    · intro b hb; simp [he, hb]
  have h3 : HasSum (fun a' => conj (g a') * e a') (conj (g a)) := by
    convert hasSum_single a (f := fun a' => conj (g a') * e a') ?_ using 1
    · simp [he]
    · intro b hb; simp [he, hb]
  have h4 : HasSum (fun a' => conj (g a') * g a')
      (∑ l ∈ L, ∑ l' ∈ L, c l * conj (c l') * (if l = l' then 1 else 0)) := by
    have : (fun a' => conj (g a') * g a') = fun a' =>
        ∑ l ∈ L, ∑ l' ∈ L, c l * conj (c l') * (conj (v l a') * v l' a') := by
      funext a'
      simp only [hg, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro l' _
      ring
    rw [this]
    apply hasSum_sum; intro l hl
    apply hasSum_sum; intro l' hl'
    exact (hon l l' (hL l hl) (hL l' hl')).mul_left _
  have hS : ∑ l ∈ L, ∑ l' ∈ L, c l * conj (c l') * (if l = l' then (1 : ℂ) else 0) =
      ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl; intro l hl
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd hl h
  have hga : g a = ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hg]
    push_cast
    apply Finset.sum_congr rfl; intro l _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have htot : HasSum (fun a' => conj (e a' - g a') * (e a' - g a'))
      (1 - g a - conj (g a) + ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ)) := by
    have := ((h1.sub h2).sub h3).add h4
    rw [hS] at this
    have hfun : (fun a' => conj (e a' - g a') * (e a' - g a')) = (fun a' =>
        conj (e a') * e a' - conj (e a') * g a' - conj (g a') * e a' + conj (g a') * g a') := by
      funext a'
      simp only [map_sub]
      ring
    rw [hfun]
    exact this
  rw [hga, Complex.conj_ofReal] at htot
  have hre := Complex.hasSum_re htot
  have hnn : 0 ≤ (1 - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) - ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ) +
      ((∑ l ∈ L, ‖c l‖ ^ 2 : ℝ) : ℂ)).re := by
    refine HasSum.nonneg (fun a' => ?_) hre
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_re]
    positivity
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hnn
  linarith

lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ x * (-Real.log y - 1) + y := by
  rcases hx.lt_or_eq with hx' | hx'
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hx' hy)
    rw [Real.log_div hx'.ne' hy.ne', inv_div] at h
    unfold Real.negMulLog
    have : x * (1 - y / x) ≤ x * (Real.log x - Real.log y) := mul_le_mul_of_nonneg_left h hx'.le
    have e : x * (1 - y / x) = x - y := by field_simp
    nlinarith
  · rw [← hx']; simp; linarith

lemma entropy_le (hz : HasSum (fun n => z n ^ 2) 1) :
    entEntropy (psiz z) ≤ seqEntropy (fun n => z n ^ 2) := by
  unfold entEntropy vnEntropy
  rw [dif_pos (spec_exists z)]
  have hs := (spec_exists z).choose_spec.choose_spec
  generalize (spec_exists z).choose_spec.choose = v at hs
  generalize (spec_exists z).choose = μ at hs ⊢
  obtain ⟨hμ0, hon, hρ⟩ := hs
  have hunit : ∀ l, μ l ≠ 0 → HasSum (fun a => ‖v l a‖ ^ 2) 1 := by
    intro l hl
    have := Complex.hasSum_re (hon l l hl hl)
    rw [if_pos rfl, Complex.one_re] at this
    have e : (fun a => (conj (v l a) * v l a).re) = fun a => ‖v l a‖ ^ 2 := by
      funext a
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [e] at this; exact this
  have hdiag : ∀ a, HasSum (fun l => μ l * ‖v l a‖ ^ 2) (z (a 0) ^ 2) := by
    intro a
    have := Complex.hasSum_re (hρ a a)
    rw [rhoA_eq, if_pos rfl, Complex.ofReal_re] at this
    have e : (fun l => ((μ l : ℂ) * v l a * conj (v l a)).re) = fun l => μ l * ‖v l a‖ ^ 2 := by
      funext l
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [e] at this; exact this
  have hzA : HasSum (fun a : Fin 1 → ℕ => z (a 0) ^ 2) 1 := by
    have := (Equiv.funUnique (Fin 1) ℕ).symm.hasSum_iff (f := fun a : Fin 1 → ℕ => z (a 0) ^ 2)
      (a := 1)
    exact this.mp hz
  have hμ1 : ∀ l, μ l ≤ 1 := by
    intro l
    by_cases hl : μ l = 0
    · rw [hl]; norm_num
    · have h1 : HasSum (fun a => μ l * ‖v l a‖ ^ 2) (μ l) := by
        simpa using (hunit l hl).mul_left (μ l)
      refine hasSum_le (fun a => ?_) h1 hzA
      exact le_hasSum (hdiag a) l (fun j _ => mul_nonneg (hμ0 j) (sq_nonneg _))
  set w : ℕ → (Fin 1 → ℕ) → ℝ := fun l a => if μ l = 0 then 0 else ‖v l a‖ ^ 2 with hwdef
  have hw0 : ∀ l a, 0 ≤ w l a := by
    intro l a; simp only [hwdef]; split_ifs <;> positivity
  have hwb : ∀ a (L : Finset ℕ), ∑ l ∈ L, w l a ≤ 1 := by
    intro a L
    have : ∑ l ∈ L, w l a = ∑ l ∈ L.filter (fun l => μ l ≠ 0), ‖v l a‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro l _
      simp only [hwdef]; split_ifs <;> simp_all
    rw [this]
    exact bessel μ v hon a _ (fun l hl => (Finset.mem_filter.mp hl).2)
  have hws : ∀ a, Summable (fun l => w l a) := fun a => summable_of_sum_le (fun l => hw0 l a) (hwb a)
  have hwt : ∀ a, ∑' l, w l a ≤ 1 := fun a => (hws a).tsum_le_of_sum_le (hwb a)
  have hwx : ∀ a, HasSum (fun l => w l a * μ l) (z (a 0) ^ 2) := by
    intro a
    have e : (fun l => w l a * μ l) = fun l => μ l * ‖v l a‖ ^ 2 := by
      funext l; simp only [hwdef]; split_ifs with hl
      · rw [hl]; ring
      · ring
    rw [e]; exact hdiag a
  have hjen : ∀ a, ∑' l, ENNReal.ofReal (w l a * Real.negMulLog (μ l)) ≤
      ENNReal.ofReal (Real.negMulLog (z (a 0) ^ 2)) := by
    intro a
    set y := z (a 0) ^ 2 with hy
    have hy0 : 0 ≤ y := sq_nonneg _
    rcases hy0.lt_or_eq with hypos | hyz
    · have hterm : ∀ l, w l a * Real.negMulLog (μ l) ≤ w l a * (μ l * (-Real.log y - 1) + y) :=
        fun l => mul_le_mul_of_nonneg_left (tangent _ _ (hμ0 l) hypos) (hw0 l a)
      have hnn : ∀ l, 0 ≤ w l a * (μ l * (-Real.log y - 1) + y) := by
        intro l
        apply mul_nonneg (hw0 l a)
        have h1 := Real.log_le_sub_one_of_pos hypos
        have h2 := hμ0 l
        have h3 := hμ1 l
        nlinarith
      have hsum : HasSum (fun l => w l a * (μ l * (-Real.log y - 1) + y))
          ((-Real.log y - 1) * y + y * ∑' l, w l a) := by
        have e : (fun l => w l a * (μ l * (-Real.log y - 1) + y)) =
            fun l => (-Real.log y - 1) * (w l a * μ l) + y * w l a := by
          funext l; ring
        rw [e]
        exact ((hwx a).mul_left _).add ((hws a).hasSum.mul_left _)
      calc ∑' l, ENNReal.ofReal (w l a * Real.negMulLog (μ l))
          ≤ ∑' l, ENNReal.ofReal (w l a * (μ l * (-Real.log y - 1) + y)) :=
            ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal (hterm l)
        _ = ENNReal.ofReal ((-Real.log y - 1) * y + y * ∑' l, w l a) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
        _ ≤ ENNReal.ofReal (Real.negMulLog y) := by
            apply ENNReal.ofReal_le_ofReal
            unfold Real.negMulLog
            have := hwt a
            nlinarith
    · have hzero : ∀ l, w l a * μ l = 0 := by
        intro l
        have h1 : HasSum (fun l => w l a * μ l) 0 := by
          have := hwx a
          rw [← hy, ← hyz] at this
          exact this
        have := (hasSum_zero_iff_of_nonneg (fun l => mul_nonneg (hw0 l a) (hμ0 l))).mp h1
        exact congrFun this l
      have : ∀ l, w l a * Real.negMulLog (μ l) = 0 := by
        intro l
        rcases mul_eq_zero.mp (hzero l) with h0 | h0
        · rw [h0, zero_mul]
        · rw [h0, Real.negMulLog_zero, mul_zero]
      simp [this]
  calc ∑' l, ENNReal.ofReal (Real.negMulLog (μ l))
      = ∑' l, ∑' a, ENNReal.ofReal (w l a * Real.negMulLog (μ l)) := by
        congr 1; funext l
        by_cases hl : μ l = 0
        · simp [hl, hwdef]
        · rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun a => mul_nonneg (hw0 l a) (Real.negMulLog_nonneg (hμ0 l) (hμ1 l)))]
          · congr 1
            simp only [hwdef, if_neg hl]
            rw [tsum_mul_right, (hunit l hl).tsum_eq, one_mul]
          · simp only [hwdef, if_neg hl]
            exact (hunit l hl).summable.mul_right _
    _ = ∑' a, ∑' l, ENNReal.ofReal (w l a * Real.negMulLog (μ l)) := ENNReal.tsum_comm
    _ ≤ ∑' a : Fin 1 → ℕ, ENNReal.ofReal (Real.negMulLog (z (a 0) ^ 2)) :=
        ENNReal.tsum_le_tsum hjen
    _ = seqEntropy (fun n => z n ^ 2) := by
        unfold seqEntropy
        exact (Equiv.funUnique (Fin 1) ℕ).tsum_eq (fun n => ENNReal.ofReal (Real.negMulLog (z n ^ 2)))

end Entropy

section FiniteCase

lemma key53 (q t : ℝ) (hq0 : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    calE q + lam q t * ((t - q) ^ 2 / (1 - q ^ 2)) =
      -Real.log (1 - q ^ 2) - lam q t * t * q + lam q t * t ^ 2 := by
  have hq1 : q < 1 := lt_of_lt_of_le hqt ht
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have h2 : 0 < t - q := by linarith
  have h3 : 0 < 1 - t * q := by nlinarith
  have h3' : 1 - q * t ≠ 0 := by intro h; nlinarith
  rw [calE_eq q hq0 hq1]
  unfold lam
  field_simp
  ring

lemma dirichlet_real (z : ℕ → ℝ) (hz : HasSum (fun n => z n ^ 2) 1)
    (hN : Summable (fun n : ℕ => (n : ℝ) * z n ^ 2)) (t : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2) ∧
    ∑' n : ℕ, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2 =
      t ^ 2 * (∑' n : ℕ, (n : ℝ) * z n ^ 2 + 1) + ∑' n : ℕ, (n : ℝ) * z n ^ 2 -
        2 * t * ∑' n : ℕ, ((n : ℝ) + 1) * z n * z (n + 1) := by
  have hA : HasSum (fun n : ℕ => ((n : ℝ) + 1) * z n ^ 2) (∑' n : ℕ, (n : ℝ) * z n ^ 2 + 1) := by
    have := hN.hasSum.add hz
    have e : (fun n : ℕ => ((n : ℝ) + 1) * z n ^ 2) = fun n : ℕ => (n : ℝ) * z n ^ 2 + z n ^ 2 := by
      funext n; ring
    rw [e]; exact this
  have hB : HasSum (fun n : ℕ => ((n : ℝ) + 1) * z (n + 1) ^ 2) (∑' n : ℕ, (n : ℝ) * z n ^ 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr hN.hasSum
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h
    have e : (fun n : ℕ => ((n : ℝ) + 1) * z (n + 1) ^ 2) =
        fun n : ℕ => ((n + 1 : ℕ) : ℝ) * z (n + 1) ^ 2 := by
      funext n; push_cast; ring
    rw [e]; exact h
  have hCs : Summable (fun n : ℕ => ((n : ℝ) + 1) * z n * z (n + 1)) := by
    refine Summable.of_norm_bounded ((hA.summable.add hB.summable).div_const 2) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    constructor
    · nlinarith [mul_nonneg h0 (sq_nonneg (z n + z (n + 1)))]
    · nlinarith [mul_nonneg h0 (sq_nonneg (z n - z (n + 1)))]
  have hsum : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2)
      (t ^ 2 * (∑' n : ℕ, (n : ℝ) * z n ^ 2 + 1) + ∑' n : ℕ, (n : ℝ) * z n ^ 2 -
        2 * t * ∑' n : ℕ, ((n : ℝ) + 1) * z n * z (n + 1)) := by
    have := ((hA.mul_left (t ^ 2)).add hB).sub (hCs.hasSum.mul_left (2 * t))
    have e : (fun n : ℕ => ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2) = fun n : ℕ =>
        t ^ 2 * (((n : ℝ) + 1) * z n ^ 2) + ((n : ℝ) + 1) * z (n + 1) ^ 2 -
          2 * t * (((n : ℝ) + 1) * z n * z (n + 1)) := by
      funext n; ring
    rw [e]; exact this
  exact ⟨hsum.summable, hsum.tsum_eq⟩

lemma finite_case (z : ℕ → ℝ) (hz : HasSum (fun n => z n ^ 2) 1)
    (hN : Summable (fun n : ℕ => (n : ℝ) * z n ^ 2)) (q t : ℝ) (hq : 0 < q) (hqt : q < t)
    (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * ((t - q) ^ 2 / (1 - q ^ 2))) ≤
      seqEntropy (fun n => z n ^ 2) + ENNReal.ofReal (lam q t) * dirichletF t z := by
  set L := lam q t with hL
  have hLpos : 0 < L := lam_pos q t hq hqt ht
  have htpos : 0 < t := lt_trans hq hqt
  set α : Fin 1 → ℝ := fun _ => L * t ^ 2 with hα
  set β : Fin 1 → ℝ := fun _ => L with hβ
  set κ : Fin 1 → ℝ := fun _ => L * t with hκ
  have hS4 := AdessoEoF.theorem_S4 1 α β κ (fun _ => by positivity) (fun _ => hLpos)
    (fun _ => by positivity) (fun _ => by simp only [hα, hβ, hκ]; nlinarith)
  simp only at hS4
  have hS := hS4.1 (psiz z) (psiz_unit z hz) (psiz_energy z hN)
  have hcal : Real.exp (-(calibW (α 0) (β 0) (κ 0))) = q := by
    rw [show κ 0 = lam q t * t from rfl,
      calib_lam q t (α 0) (β 0) hq hqt ht (by simp only [hα, hβ, hL]; ring), neg_neg,
      Real.exp_log hq]
  simp only [hcal, Fin.sum_univ_one] at hS
  rw [Texp_eq, Fin.sum_univ_one, NA_psiz, NB_psiz, Sab_psiz] at hS
  set N := ∑' n : ℕ, (n : ℝ) * z n ^ 2 with hNdef
  set X := ∑' n : ℕ, ((n : ℝ) + 1) * z n * z (n + 1) with hXdef
  obtain ⟨hFs, hFeq⟩ := dirichlet_real z hz hN t
  have hD : dirichletF t z = ENNReal.ofReal (t ^ 2 * (N + 1) + N - 2 * t * X) := by
    unfold dirichletF
    rw [← hFeq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hFs]
  have hent := entropy_le z hz
  by_cases htop : seqEntropy (fun n => z n ^ 2) = ⊤
  · rw [htop, top_add]; exact le_top
  have hEt : entEntropy (psiz z) ≠ ⊤ := ne_top_of_le_ne_top htop hent
  set E := (entEntropy (psiz z)).toReal with hEdef
  set S := (seqEntropy (fun n => z n ^ 2)).toReal with hSdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hES : E ≤ S := ENNReal.toReal_mono htop hent
  have hEeq : entEntropy (psiz z) = ENNReal.ofReal E := (ENNReal.ofReal_toReal hEt).symm
  have hSeq : seqEntropy (fun n => z n ^ 2) = ENNReal.ofReal S := (ENNReal.ofReal_toReal htop).symm
  have hreal : -Real.log (1 - q ^ 2) - κ 0 * q ≤ E + (α 0 * N + β 0 * N - 2 * κ 0 * X) := by
    rw [hEeq, EReal.coe_ennreal_ofReal, max_eq_left hE0, ← EReal.coe_add] at hS
    exact EReal.coe_le_coe_iff.mp hS
  have hFnn : 0 ≤ t ^ 2 * (N + 1) + N - 2 * t * X := by
    rw [← hFeq]; exact tsum_nonneg fun n => by positivity
  rw [hSeq, hD, ← ENNReal.ofReal_mul hLpos.le, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hLpos.le hFnn)]
  apply ENNReal.ofReal_le_ofReal
  rw [key53 q t hq hqt ht]
  simp only [hα, hβ, hκ] at hreal
  nlinarith

end FiniteCase

section Trunc

lemma exists_small (z : ℕ → ℝ) (hz : Summable (fun n => z n ^ 2)) (ε : ℝ) (hε : 0 < ε) (K0 : ℕ) :
    ∃ K, K0 ≤ K ∧ ((K : ℝ) + 1) * z K ^ 2 < ε := by
  by_contra h
  push Not at h
  have hs : Summable (fun n => z (n + K0) ^ 2) := (summable_nat_add_iff K0).mpr hz
  have h2 : Summable (fun n : ℕ => ε / (((n + K0 : ℕ) : ℝ) + 1)) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    have := h (n + K0) (Nat.le_add_left _ _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : Summable (fun n : ℕ => 1 / ((n + (K0 + 1) : ℕ) : ℝ)) := by
    have := h2.div_const ε
    refine this.congr fun n => ?_
    push_cast
    field_simp
    ring
  have h4 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (K0 + 1)).mp h3
  exact Real.not_summable_one_div_natCast h4

lemma negMulLog_div (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) :
    Real.negMulLog (x / s) = Real.negMulLog x / s + x / s * Real.log s := by
  rcases hx.lt_or_eq with hx' | hx'
  · unfold Real.negMulLog
    rw [Real.log_div hx'.ne' hs.ne']
    field_simp
    ring
  · rw [← hx']; simp

lemma trunc_bound (z : ℕ → ℝ) (hz0 : ∀ n, 0 ≤ z n) (hz : HasSum (fun n => z n ^ 2) 1)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1)
    (hHs : Summable (fun n => Real.negMulLog (z n ^ 2)))
    (hFs : Summable (fun n : ℕ => ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2))
    (K : ℕ) (hsK : 0 < ∑ n ∈ Finset.range (K + 1), z n ^ 2) :
    (∑ n ∈ Finset.range (K + 1), z n ^ 2) * (calE q + lam q t * ((t - q) ^ 2 / (1 - q ^ 2))) ≤
      ∑' n, Real.negMulLog (z n ^ 2) +
        lam q t * ∑' n : ℕ, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2 +
          lam q t * (((K : ℝ) + 1) * z K ^ 2) := by
  set sK := ∑ n ∈ Finset.range (K + 1), z n ^ 2 with hsKdef
  set L := lam q t with hL
  have hLpos : 0 < L := lam_pos q t hq hqt ht
  have hs1 : sK ≤ 1 := by
    rw [← hz.tsum_eq]
    exact hz.summable.sum_le_tsum _ (fun n _ => sq_nonneg _)
  set zK : ℕ → ℝ := fun n => if n ≤ K then z n / Real.sqrt sK else 0 with hzK
  have hsq : ∀ n, n ≤ K → zK n ^ 2 = z n ^ 2 / sK := by
    intro n hn
    simp only [hzK, if_pos hn, div_pow, Real.sq_sqrt hsK.le]
  have hzK0 : ∀ n, K < n → zK n = 0 := by
    intro n hn; simp only [hzK, if_neg (not_le.mpr hn)]
  have hzK2 : HasSum (fun n => zK n ^ 2) 1 := by
    have h : HasSum (fun n => zK n ^ 2) (∑ n ∈ Finset.range (K + 1), zK n ^ 2) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        rw [hzK0 n (by omega)]; ring)
    have e : ∑ n ∈ Finset.range (K + 1), zK n ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun n hn => hsq n (by rw [Finset.mem_range] at hn; omega),
        ← Finset.sum_div, div_self hsK.ne']
    rw [e] at h; exact h
  have hNK : Summable (fun n : ℕ => (n : ℝ) * zK n ^ 2) := by
    apply summable_of_ne_finset_zero (s := Finset.range (K + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hzK0 n (by omega)]; ring
  have fc := finite_case zK hzK2 hNK q t hq hqt ht
  -- entropy of the truncation
  set A := ∑ n ∈ Finset.range (K + 1), Real.negMulLog (z n ^ 2 / sK) with hA
  have hAeq : seqEntropy (fun n => zK n ^ 2) = ENNReal.ofReal A := by
    unfold seqEntropy
    dsimp only
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    · rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [hsq n (by rw [Finset.mem_range] at hn; omega)]
      · intro n hn
        apply Real.negMulLog_nonneg (by positivity)
        rw [div_le_one hsK]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) hn
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hzK0 n (by omega)]; simp
  have hAle : A ≤ (∑' n, Real.negMulLog (z n ^ 2)) / sK := by
    have e : A = (∑ n ∈ Finset.range (K + 1), Real.negMulLog (z n ^ 2)) / sK + Real.log sK := by
      rw [hA, Finset.sum_congr rfl fun n _ => negMulLog_div (z n ^ 2) sK (sq_nonneg _) hsK,
        Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hsK.ne', one_mul]
    rw [e]
    have h1 : Real.log sK ≤ 0 := Real.log_nonpos hsK.le hs1
    have h2 : ∑ n ∈ Finset.range (K + 1), Real.negMulLog (z n ^ 2) ≤ ∑' n, Real.negMulLog (z n ^ 2) :=
      hHs.sum_le_tsum _ (fun n _ => Real.negMulLog_nonneg (sq_nonneg _)
        (by have := le_hasSum hz n (fun j _ => sq_nonneg (z j)); exact this))
    have h3 : (∑ n ∈ Finset.range (K + 1), Real.negMulLog (z n ^ 2)) / sK ≤
        (∑' n, Real.negMulLog (z n ^ 2)) / sK := div_le_div_of_nonneg_right h2 hsK.le
    linarith
  -- Dirichlet form of the truncation
  set B := ∑ n ∈ Finset.range (K + 1), ((n : ℝ) + 1) * (t * zK n - zK (n + 1)) ^ 2 with hB
  have hBeq : dirichletF t zK = ENNReal.ofReal B := by
    unfold dirichletF
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    · rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hzK0 n (by omega), hzK0 (n + 1) (by omega)]; simp
  have hBle : B ≤ ((∑' n : ℕ, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2) +
      ((K : ℝ) + 1) * z K ^ 2) / sK := by
    have e : B = ((∑ n ∈ Finset.range K, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2) +
        ((K : ℝ) + 1) * t ^ 2 * z K ^ 2) / sK := by
      rw [hB, Finset.sum_range_succ, add_div, Finset.sum_div]
      congr 1
      · apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_range] at hn
        simp only [hzK, if_pos (show n ≤ K by omega), if_pos (show n + 1 ≤ K by omega)]
        have e1 : t * (z n / Real.sqrt sK) - z (n + 1) / Real.sqrt sK =
            (t * z n - z (n + 1)) / Real.sqrt sK := by ring
        rw [e1, div_pow, Real.sq_sqrt hsK.le]
        ring
      · simp only [hzK, if_pos le_rfl, if_neg (show ¬ K + 1 ≤ K by omega)]
        have e1 : t * (z K / Real.sqrt sK) - 0 = (t * z K) / Real.sqrt sK := by ring
        rw [e1, div_pow, Real.sq_sqrt hsK.le]
        ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hsK.le
    have h1 : ∑ n ∈ Finset.range K, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2 ≤
        ∑' n : ℕ, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2 :=
      hFs.sum_le_tsum _ (fun n _ => by positivity)
    have h2 : ((K : ℝ) + 1) * t ^ 2 * z K ^ 2 ≤ ((K : ℝ) + 1) * z K ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [lt_trans hq hqt]
      have h0 : 0 ≤ ((K : ℝ) + 1) * z K ^ 2 := by positivity
      nlinarith
    linarith
  have hA0 : 0 ≤ A := by
    rw [hA]
    refine Finset.sum_nonneg fun n hn => Real.negMulLog_nonneg (by positivity) ?_
    rw [div_le_one hsK]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) hn
  have hB0 : 0 ≤ B := by
    rw [hB]; exact Finset.sum_nonneg fun n _ => by positivity
  rw [hAeq, hBeq, ← ENNReal.ofReal_mul hLpos.le,
    ← ENNReal.ofReal_add hA0 (mul_nonneg hLpos.le hB0)] at fc
  have hfc := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hA0 (mul_nonneg hLpos.le hB0))).mp fc
  have key : calE q + L * ((t - q) ^ 2 / (1 - q ^ 2)) ≤
      ((∑' n, Real.negMulLog (z n ^ 2)) + L * ((∑' n : ℕ, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2) +
        ((K : ℝ) + 1) * z K ^ 2)) / sK := by
    rw [add_div, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left hBle hLpos.le
    linarith
  rw [le_div_iff₀ hsK] at key
  linarith

end Trunc

end W53

theorem solution (z : ℕ → ℝ) (hz0 : ∀ n, 0 ≤ z n) (hz : HasSum (fun n => z n ^ 2) 1)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * ((t - q) ^ 2 / (1 - q ^ 2))) ≤
      seqEntropy (fun n => z n ^ 2) + ENNReal.ofReal (lam q t) * dirichletF t z := by
  set L := lam q t with hL
  set C := calE q + lam q t * ((t - q) ^ 2 / (1 - q ^ 2)) with hCdef
  have hLpos : 0 < L := W53.lam_pos q t hq hqt ht
  by_cases hH : seqEntropy (fun n => z n ^ 2) = ⊤
  · rw [hH, top_add]; exact le_top
  by_cases hF : dirichletF t z = ⊤
  · rw [hF, ENNReal.mul_top (by simpa using hLpos), add_top]; exact le_top
  have hz1 : ∀ n, z n ^ 2 ≤ 1 := fun n => le_hasSum hz n (fun j _ => sq_nonneg _)
  have hHs : Summable (fun n => Real.negMulLog (z n ^ 2)) := by
    have := ENNReal.summable_toReal hH
    exact this.congr fun n => ENNReal.toReal_ofReal (Real.negMulLog_nonneg (sq_nonneg _) (hz1 n))
  have hFs : Summable (fun n : ℕ => ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2) := by
    have := ENNReal.summable_toReal hF
    exact this.congr fun n => ENNReal.toReal_ofReal (by positivity)
  set Hr := ∑' n, Real.negMulLog (z n ^ 2) with hHr
  set Fr := ∑' n : ℕ, ((n : ℝ) + 1) * (t * z n - z (n + 1)) ^ 2 with hFr
  have hH0 : 0 ≤ Hr := tsum_nonneg fun n => Real.negMulLog_nonneg (sq_nonneg _) (hz1 n)
  have hF0 : 0 ≤ Fr := tsum_nonneg fun n => by positivity
  have hHeq : seqEntropy (fun n => z n ^ 2) = ENNReal.ofReal Hr := by
    unfold seqEntropy
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => Real.negMulLog_nonneg (sq_nonneg _) (hz1 n)) hHs]
  have hFeq : dirichletF t z = ENNReal.ofReal Fr := by
    unfold dirichletF
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hFs]
  suffices hreal : C ≤ Hr + L * Fr by
    rw [hHeq, hFeq, ← ENNReal.ofReal_mul hLpos.le,
      ← ENNReal.ofReal_add hH0 (mul_nonneg hLpos.le hF0)]
    exact ENNReal.ofReal_le_ofReal hreal
  by_contra hlt
  push Not at hlt
  set δ := C - (Hr + L * Fr) with hδdef
  have hδ : 0 < δ := by linarith
  have hC : 0 < C := by nlinarith [mul_nonneg hLpos.le hF0]
  have hlim : Filter.Tendsto (fun K => ∑ n ∈ Finset.range (K + 1), z n ^ 2) Filter.atTop
      (nhds 1) := (hz.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  set η := min (δ / (3 * C)) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨K0, hK0⟩ : ∃ K0, ∀ K ≥ K0, 1 - η < ∑ n ∈ Finset.range (K + 1), z n ^ 2 :=
    Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨K, hK, hsmall⟩ := W53.exists_small z hz.summable (δ / (3 * L)) (by positivity) K0
  have hsK := hK0 K hK
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hspos : 0 < ∑ n ∈ Finset.range (K + 1), z n ^ 2 := by linarith
  have hb := W53.trunc_bound z hz0 hz q t hq hqt ht hHs hFs K hspos
  have h1 : L * (((K : ℝ) + 1) * z K ^ 2) < δ / 3 := by
    calc L * (((K : ℝ) + 1) * z K ^ 2) < L * (δ / (3 * L)) := mul_lt_mul_of_pos_left hsmall hLpos
      _ = δ / 3 := by field_simp
  have h2 : (1 - η) * C ≤ (∑ n ∈ Finset.range (K + 1), z n ^ 2) * C :=
    mul_le_mul_of_nonneg_right hsK.le hC.le
  have h3 : η * C ≤ δ / 3 := by
    have : η ≤ δ / (3 * C) := min_le_left _ _
    calc η * C ≤ δ / (3 * C) * C := mul_le_mul_of_nonneg_right this hC.le
      _ = δ / 3 := by field_simp
  have hb' : (∑ n ∈ Finset.range (K + 1), z n ^ 2) * C ≤ Hr + L * Fr + L * (((K : ℝ) + 1) * z K ^ 2) := by
    simpa [hCdef, hL] using hb
  nlinarith
