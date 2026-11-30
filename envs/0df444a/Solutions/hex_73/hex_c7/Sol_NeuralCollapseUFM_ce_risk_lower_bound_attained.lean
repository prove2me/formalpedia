-- Prove2me | solution 1 for NeuralCollapseUFM.ce_risk_lower_bound_attained
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:11:10.575135+00:00
-- url     : https://prove2.me/submissions/ca730010-3c93-4eb6-b537-f02bd82f0552

import Mathlib
import Definitions.hex_43.hex_76.Def_NeuralCollapseUFM_Basic

open Matrix Filter Topology

namespace NeuralCollapseUFM

theorem _root_.solution {K d n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (lamW lamH lamb : ℝ) (hW : 0 < lamW) (hH : 0 < lamH) (hb : 0 < lamb)
    (x : Params K d n) (hx : IsCriticalPoint (objective lamW lamH lamb) x) (c1 : ℝ)
    (hc1 : 0 < c1) :
    ceRisk (logits x.1 x.2.1 x.2.2) =
        -(frobSq x.1) / ((1 + c1) * ((K : ℝ) - 1)) * Real.sqrt (lamW / (lamH * n)) + cTwo K c1 ↔
      (∀ k l, Real.sqrt (sqNorm (x.1 k)) = Real.sqrt (sqNorm (x.1 l))) ∧
      (∃ b0 : ℝ, x.2.2 = fun _ => b0) ∧
      (∀ i, (1 / (K : ℝ)) • (∑ j, fun r => x.2.1 r (j, i)) = 0) ∧
      (∀ k i, Real.sqrt (lamW / (lamH * n)) • x.1 k = fun r => x.2.1 r (k, i)) ∧
      x.1 * x.1ᵀ = (frobSq x.1 / ((K : ℝ) - 1)) • (1 - (1 / (K : ℝ)) • onesMat K) ∧
      c1 = (((K : ℝ) - 1) *
        Real.exp (-(frobSq x.1 / ((K : ℝ) - 1)) * Real.sqrt (lamW / (lamH * n))))⁻¹ := by
  classical
  let s := Real.sqrt (lamW / (lamH * n))
  let a := frobSq x.1 / ((K : ℝ) - 1)
  constructor
  swap
  · rintro ⟨_, ⟨b0, hb0⟩, _, halign, hgram, hc⟩
    have cols (j k : Fin K) (i : Fin n) :
        logits x.1 x.2.1 x.2.2 j (k,i) =
        s * (a * ((if j = k then 1 else 0) - 1 / K)) + b0 := by
      have hh (r : Fin d) : x.2.1 r (k,i) = s * x.1 k r :=
        (congrFun (halign k i) r).symm
      have hg := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ => M j k) hgram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.one_apply, onesMat, Matrix.of_apply, mul_one] at hg
      simp only [logits, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, hb0, hh]
      change _ + b0 = s * ((frobSq x.1 / ((K : ℝ) - 1)) * ((if j = k then 1 else 0) - 1 / K)) + b0
      rw [← hg]
      simp only [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      ring
    have gap (k j : Fin K) (i : Fin n) (hj : j ≠ k) :
        logits x.1 x.2.1 x.2.2 j (k,i) - logits x.1 x.2.1 x.2.2 k (k,i) = -a * s := by
      rw [cols, cols]
      simp [hj]
      ring
    have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
    have hk1 : (0:ℝ) < K - 1 := by linarith
    have hcn : c1 ≠ 0 := hc1.ne'
    have hc' : c1 = (((K : ℝ) - 1) * Real.exp (-a * s))⁻¹ := hc
    have he : (K - 1 : ℝ) * Real.exp (-a * s) = c1⁻¹ := by simp [hc']
    have loss (k : Fin K) (i : Fin n) :
        ceLoss (fun j => logits x.1 x.2.1 x.2.2 j (k,i)) k = Real.log ((1+c1)/c1) := by
      let z := fun j => logits x.1 x.2.1 x.2.2 j (k,i)
      change ceLoss z k = _
      rw [ceLoss, ← Real.log_inv, inv_div, Finset.sum_div]
      congr 1
      simp_rw [← Real.exp_sub]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      have hoff : ∑ j ∈ Finset.univ.erase k, Real.exp (z j - z k) =
          ((K:ℝ)-1) * Real.exp (-a*s) := by
        rw [Finset.sum_congr rfl (fun j hj => congrArg Real.exp
          (gap k j i (Finset.ne_of_mem_erase hj)))]
        simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ K)]
      rw [hoff, he]
      simp
      field_simp
    have risk : ceRisk (logits x.1 x.2.1 x.2.2) = Real.log ((1+c1)/c1) := by
      unfold ceRisk
      simp [loss]
      field_simp
      <;> first | positivity | ring
    rw [risk]
    have hl := congrArg Real.log he
    rw [Real.log_mul hk1.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_inv] at hl
    have hcpos : 0 < 1+c1 := by positivity
    unfold cTwo
    rw [Real.log_mul hcpos.ne' hk1.ne', Real.log_div hcpos.ne' hc1.ne']
    dsimp [a,s] at hl
    field_simp [hcpos.ne', hk1.ne'] at hl ⊢
    linarith only [hl]
  · intro equality
    have cl_main {K : ℕ} (hK : 2 ≤ K) (z : Fin K → ℝ) (k : Fin K) (c1 : ℝ)
        (hc1 : 0 < c1) :
        1 / (1 + c1) * ((∑ i, z i) - K * z k) / ((K : ℝ) - 1) + cTwo K c1 ≤ ceLoss z k ∧
        (ceLoss z k = 1 / (1 + c1) * ((∑ i, z i) - K * z k) / ((K : ℝ) - 1) + cTwo K c1 ↔
          (∀ i j, i ≠ k → j ≠ k → z i = z j) ∧
            c1 = (((K : ℝ) - 1) * Real.exp (((∑ i, z i) - K * z k) / ((K : ℝ) - 1)))⁻¹) := open Finset in by
      clear * - hK hc1
      have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
      set t := univ.erase k with ht
      have hct : (t.card : ℝ) = (K : ℝ) - 1 := by
        rw [ht, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega : 1 ≤ K)]; simp
      set w : ℝ := 1 / ((K : ℝ) - 1) with hw
      set T : ℝ := ((∑ i, z i) - K * z k) / ((K : ℝ) - 1) with hT
      set d : Fin K → ℝ := fun i => z i - z k with hd
      have hw1 : ∑ i ∈ t, w = 1 := by
        rw [sum_const, nsmul_eq_mul, hct, hw]; field_simp
      have hwd : ∑ i ∈ t, w • d i = T := by
        simp only [smul_eq_mul, ← mul_sum, hd, sum_sub_distrib, sum_const, nsmul_eq_mul, hct]
        rw [ht, sum_erase_eq_sub (mem_univ k), hw, hT]
        field_simp; ring
      set A : ℝ := ∑ i ∈ t, w • Real.exp (d i) with hAdef
      have hjen := strictConvexOn_exp.convexOn.map_sum_le (t := t) (w := fun _ => w) (p := d)
        (fun _ _ => by rw [hw]; positivity) hw1 (fun _ _ => Set.mem_univ _)
      rw [hwd] at hjen
      have hjeq := strictConvexOn_exp.map_sum_eq_iff_of_pos (t := t) (w := fun _ => w) (p := d)
        (fun _ _ => by rw [hw]; positivity) hw1 (fun _ _ => Set.mem_univ _)
      rw [hwd] at hjeq
      -- A ≥ exp T ; loss = log (1 + (K-1) A)
      have hA : 1 + ((K : ℝ) - 1) * A = (∑ i, Real.exp (z i)) / Real.exp (z k) := by
        have : ((K : ℝ) - 1) * A = ∑ i ∈ t, Real.exp (z i) / Real.exp (z k) := by
          rw [hAdef, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [smul_eq_mul, hd, Real.exp_sub, hw]; field_simp
        rw [this, ← sum_div, ht, sum_erase_eq_sub (mem_univ k)]
        field_simp; ring
      have hL : ceLoss z k = Real.log (1 + ((K : ℝ) - 1) * A) := by
        rw [hA, ceLoss, ← Real.log_inv, inv_div]
      have hET : 0 < Real.exp T := Real.exp_pos T
      -- concavity step
      set p : ℝ := 1 / (1 + c1) with hp
      set q : ℝ := c1 / (1 + c1) with hq
      have hp0 : 0 < p := by rw [hp]; positivity
      have hq0 : 0 < q := by rw [hq]; positivity
      have hpq : q + p = 1 := by rw [hp, hq]; field_simp; ring
      set a : ℝ := (1 + c1) / c1 with ha
      set b : ℝ := (1 + c1) * ((K : ℝ) - 1) * Real.exp T with hb
      have ha0 : 0 < a := by rw [ha]; positivity
      have hb0 : 0 < b := by rw [hb]; positivity
      have hab : q • a + p • b = 1 + ((K : ℝ) - 1) * Real.exp T := by
        rw [smul_eq_mul, smul_eq_mul, hq, ha, hp, hb]; field_simp
      have hlogs : q • Real.log a + p • Real.log b = p * T + cTwo K c1 := by
        rw [smul_eq_mul, smul_eq_mul, hb, Real.log_mul (by positivity) hET.ne', Real.log_exp, cTwo,
          hp, hq, ha]
        ring
      have hconc : q • Real.log a + p • Real.log b ≤ Real.log (q • a + p • b) :=
        strictConcaveOn_log_Ioi.concaveOn.2 ha0 hb0 hq0.le hp0.le hpq
      have hstrict : a ≠ b → q • Real.log a + p • Real.log b < Real.log (q • a + p • b) :=
        fun hne => strictConcaveOn_log_Ioi.2 ha0 hb0 hne hq0 hp0 hpq
      rw [hab, hlogs] at hconc
      have hgoal : 1 / (1 + c1) * ((∑ i, z i) - K * z k) / ((K : ℝ) - 1) = p * T := by
        rw [hp, hT]; ring
      rw [hgoal, hL]
      have hmono : Real.log (1 + ((K : ℝ) - 1) * Real.exp T) ≤ Real.log (1 + ((K : ℝ) - 1) * A) :=
        Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left (show Real.exp T ≤ A from hjen) hK1.le) _)
      refine ⟨hconc.trans hmono, ⟨fun heq => ?_, fun ⟨hz, hc⟩ => ?_⟩⟩
      · have e1 : Real.log (1 + ((K : ℝ) - 1) * Real.exp T) = p * T + cTwo K c1 := by linarith only [hconc,hmono,heq]
        have e2 : Real.log (1 + ((K : ℝ) - 1) * Real.exp T) = Real.log (1 + ((K : ℝ) - 1) * A) := by
          linarith only [heq,e1]
        have hApos : 0 < 1 + ((K : ℝ) - 1) * Real.exp T := by positivity
        have e3 : 1 + ((K : ℝ) - 1) * Real.exp T = 1 + ((K : ℝ) - 1) * A :=
          Real.log_injOn_pos hApos (by
            show 0 < 1 + ((K : ℝ) - 1) * A
            exact hApos.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (show Real.exp T ≤ A from hjen) hK1.le) _)) e2
        have e4 : Real.exp T = A := by
          have := mul_left_cancel₀ hK1.ne' (by linarith only [e3] : ((K : ℝ) - 1) * Real.exp T = ((K : ℝ) - 1) * A)
          exact this
        have hjall := hjeq.1 (by simpa [hAdef] using e4)
        have hab' : a = b := by
          by_contra hne
          have := hstrict hne
          rw [hab, hlogs] at this
          linarith only [e1,this]
        refine ⟨fun i j hi hj => ?_, ?_⟩
        · have := hjall (mem_erase.2 ⟨hi, mem_univ i⟩) (mem_erase.2 ⟨hj, mem_univ j⟩)
          simpa [hd] using this
        · rw [ha, hb] at hab'
          have hprod : ((K:ℝ)-1)*Real.exp T ≠ 0 := by positivity
          rw [← one_div, eq_div_iff hprod]
          have hh := (div_eq_iff hc1.ne').mp hab'
          apply mul_left_cancel₀ (by positivity : 1+c1 ≠ 0)
          linarith only [hh]
      · have hall : ∀ i ∈ t, ∀ j ∈ t, d i = d j := by
          intro i hi j hj
          simp only [hd]
          rw [hz i j (ne_of_mem_erase hi) (ne_of_mem_erase hj)]
        have e4 : Real.exp T = A := by simpa [hAdef] using hjeq.2 (fun i hi j hj => hall i hi j hj)
        have hab' : a = b := by
          rw [ha, hb, hc]
          have : ((K : ℝ) - 1) * Real.exp T ≠ 0 := by positivity
          field_simp
        rw [← e4, ← hab, ← hlogs, hab', ← add_smul, ← add_smul, hpq, one_smul, one_smul]

    have cp_ce_diff {K n : ℕ} (hK : 2 ≤ K) (Z C : Matrix (Fin K) (Fin K × Fin n) ℝ) :
        DifferentiableAt ℝ (fun s : ℝ => ceRisk (Z - s • C)) 0 := by
      have hne : ∀ (s : ℝ) (c : Fin K × Fin n), 0 < ∑ l, Real.exp ((Z - s • C) l c) := by
        intro s c
        have : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact Finset.sum_pos (fun _ _ => Real.exp_pos _) this
      unfold ceRisk ceLoss
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun i _ => ?_) _
      refine DifferentiableAt.neg (DifferentiableAt.log ?_ ?_)
      · refine DifferentiableAt.div (by fun_prop) (by fun_prop) ?_
        have := hne 0 (k, i); simpa using this.ne'
      · have := hne 0 (k, i)
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
        exact (div_pos (Real.exp_pos _) this).ne'

    have cp_frob {m p : Type} [Fintype m] [Fintype p] (A B : Matrix m p ℝ) :
        HasDerivAt (fun t : ℝ => frobSq (A + t • B)) (∑ i, ∑ j, 2 * A i j * B i j) 0 := by
      unfold frobSq
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have h : HasDerivAt (fun t : ℝ => A i j + t * B i j) (B i j) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (B i j)).const_add (A i j)
      have e : (fun t : ℝ => (A i j + t * B i j) ^ 2) = fun t => (A i j + t * B i j) * (A i j + t * B i j) := by
        funext t; ring
      rw [e]
      exact (h.mul h).congr_deriv (by ring)


    have cp_key {K d n : ℕ} (hK : 2 ≤ K) (lamW lamH lamb : ℝ)
        (x : Params K d n) (hx : IsCriticalPoint (objective lamW lamH lamb) x)
        (S : Matrix (Fin d) (Fin d) ℝ) :
        lamW / 2 * (∑ i, ∑ j, 2 * x.1 i j * (x.1 * S) i j) +
          lamH / 2 * (∑ i, ∑ j, 2 * x.2.1 i j * (-(S * x.2.1)) i j) = 0 := by
      obtain ⟨W, H, b⟩ := x
      set φ : ℝ → ℝ := fun s => ceRisk (logits W H b - s • (W * S * (S * H))) with hφ
      have hfun : (fun t : ℝ => objective lamW lamH lamb ((W, H, b) + t • ((W * S, -(S * H), 0) : Params K d n))) =
          fun t => φ (t ^ 2) + lamW / 2 * frobSq (W + t • (W * S)) +
            lamH / 2 * frobSq (H + t • (-(S * H))) + lamb / 2 * sqNorm b := by
        funext t
        have hL : logits (W + t • (W * S)) (H + t • -(S * H)) b = logits W H b - t ^ 2 • (W * S * (S * H)) := by
          unfold logits
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
            Matrix.neg_mul, Matrix.mul_assoc]
          module
        simp only [objective, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
          add_zero, hφ]
        rw [hL]
      have h1 := hx ((W * S, -(S * H), 0) : Params K d n)
      rw [hfun] at h1
      have hd : DifferentiableAt ℝ φ 0 := cp_ce_diff hK _ _
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0:ℝ)
      have hcomp : HasDerivAt (fun t : ℝ => φ (t ^ 2)) (deriv φ 0 * 0) 0 := by
        have : HasDerivAt φ (deriv φ 0) ((0:ℝ) ^ 2) := by
          rw [show (0:ℝ) ^ 2 = 0 by norm_num]; exact hd.hasDerivAt
        exact HasDerivAt.comp (h₂ := φ) (h := fun t : ℝ => t ^ 2) (0:ℝ) this hsq
      have h2 := ((hcomp.add ((cp_frob W (W * S)).const_mul (lamW / 2))).add
        ((cp_frob H (-(S * H))).const_mul (lamH / 2))).add_const (lamb / 2 * sqNorm b)
      have := h1.unique h2
      simp only [mul_zero, zero_add] at this
      simpa using this.symm

    have rl_col {K d : ℕ} (W : Matrix (Fin K) (Fin d) ℝ) (Hc : Fin d → ℝ) (b : Fin K → ℝ) (k : Fin K) :
        (∑ j, ((∑ a, W j a * Hc a) + b j)) - (K : ℝ) * ((∑ a, W k a * Hc a) + b k) =
          (∑ a, ((∑ j, W j a) - (K : ℝ) * W k a) * Hc a) + ((∑ j, b j) - (K : ℝ) * b k) := by
      simp only [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hm : (K : ℝ) * ∑ a, W k a * Hc a = ∑ a, (K : ℝ) * W k a * Hc a := by
        rw [Finset.mul_sum]; simp only [mul_assoc]
      rw [mul_add, hm]
      ring

    have rl_b {K n : ℕ} (b : Fin K → ℝ) :
        ∑ k : Fin K, ∑ i : Fin n, ((∑ j, b j) - (K : ℝ) * b k) = 0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring

    have rl_u {K d : ℕ} (W : Matrix (Fin K) (Fin d) ℝ) :
        ∑ k, ∑ a, ((∑ j, W j a) - (K : ℝ) * W k a) ^ 2 ≤ (K : ℝ) ^ 2 * frobSq W := by
      unfold frobSq
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => W i j ^ 2), Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e : ∑ k : Fin K, ((∑ j, W j a) - (K : ℝ) * W k a) ^ 2 =
          (K : ℝ) ^ 2 * ∑ k, W k a ^ 2 - K * (∑ j, W j a) ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [e]
      have : 0 ≤ (K : ℝ) * (∑ j, W j a) ^ 2 := by positivity
      linarith only [this]
    have hbal : frobSq x.1 = lamH / lamW * frobSq x.2.1 := by
      have h := cp_key hK lamW lamH lamb x hx 1
      simp only [Matrix.mul_one,Matrix.one_mul,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib,
        mul_assoc, ← sq, ← Finset.mul_sum] at h
      unfold frobSq
      field_simp
      linarith only [h]
    obtain ⟨W, H, b⟩ := x
    simp only at hbal equality ⊢
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set A : ℝ := 1 / (1 + c1) with hA
    have hA0 : 0 < A := by positivity
    set u : Fin K → Fin d → ℝ := fun k a => (∑ j, W j a) - (K : ℝ) * W k a with hu
    set X : ℝ := ∑ k : Fin K, ∑ i : Fin n, ∑ a, u k a * H a (k, i) with hX
    -- step 1
    have hcol : ∀ k i, (∑ j, logits W H b j (k, i)) - (K : ℝ) * logits W H b k (k, i) =
        (∑ a, u k a * H a (k, i)) + ((∑ j, b j) - (K : ℝ) * b k) := by
      intro k i
      simp only [logits, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, hu]
      exact rl_col W (fun a => H a (k, i)) b k
    have hsumD : ∑ k : Fin K, ∑ i : Fin n,
        ((∑ j, logits W H b j (k, i)) - (K : ℝ) * logits W H b k (k, i)) = X := by
      simp only [hcol, Finset.sum_add_distrib, rl_b, add_zero, hX]
    have h1 : cTwo K c1 + A / (((K : ℝ) - 1) * (K * n)) * X ≤ ceRisk (logits W H b) := by
      unfold ceRisk
      have hle : ∑ k : Fin K, ∑ i : Fin n, (A * ((∑ j, logits W H b j (k, i)) - (K : ℝ) * logits W H b k (k, i)) / ((K : ℝ) - 1) + cTwo K c1)
          ≤ ∑ k, ∑ i, ceLoss (fun j => logits W H b j (k, i)) k :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
          (cl_main hK (fun j => logits W H b j (k, i)) k c1 hc1).1
      have hev : ∑ k : Fin K, ∑ i : Fin n, (A * ((∑ j, logits W H b j (k, i)) - (K : ℝ) * logits W H b k (k, i)) / ((K : ℝ) - 1) + cTwo K c1)
          = A / ((K : ℝ) - 1) * X + (K * n) * cTwo K c1 := by
        rw [← hsumD]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        · ring
      rw [hev] at hle
      have hKn : (0 : ℝ) < K * n := by positivity
      rw [show cTwo K c1 + A / (((K : ℝ) - 1) * (K * n)) * X = 1 / ((K : ℝ) * n) * (A / ((K : ℝ) - 1) * X + (K * n) * cTwo K c1) by
        field_simp; ring]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K × Fin n × Fin d))
      (fun p => u p.1 p.2.2) (fun p => H p.2.2 (p.1, p.2.1))
    simp only [Fintype.sum_prod_type] at hCS
    have hU : ∑ k : Fin K, ∑ i : Fin n, ∑ a, u k a ^ 2 ≤ n * ((K : ℝ) ^ 2 * frobSq W) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rl_u W) (by positivity)
    have hHf : ∑ k : Fin K, ∑ i : Fin n, ∑ a, H a (k, i) ^ 2 = frobSq H := by
      unfold frobSq
      conv_rhs => rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    have hfW : 0 ≤ frobSq W := by unfold frobSq; positivity
    have hfH : 0 ≤ frobSq H := by unfold frobSq; positivity
    rw [hHf] at hCS
    have hX2 : X ^ 2 ≤ (K : ℝ) ^ 2 * n * frobSq W * frobSq H := by
      calc X ^ 2 ≤ _ := hCS
        _ ≤ n * ((K : ℝ) ^ 2 * frobSq W) * frobSq H := mul_le_mul_of_nonneg_right hU hfH
        _ = _ := by ring
    set sq := Real.sqrt (lamW / (lamH * n)) with hsqd
    have hsq : sq ^ 2 = lamW / (lamH * n) := Real.sq_sqrt (by positivity)
    have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
    have hR : ((K : ℝ) * n * frobSq W * sq) ^ 2 = (K : ℝ) ^ 2 * n * frobSq W * frobSq H := by
      rw [mul_pow, hsq]
      conv_lhs => rw [show ((K : ℝ) * n * frobSq W) ^ 2 = (K : ℝ) ^ 2 * n ^ 2 * frobSq W * frobSq W by ring]
      rw [hbal]; field_simp
    have hR0 : 0 ≤ (K : ℝ) * n * frobSq W * sq := by positivity
    have hlow := (abs_le_of_sq_le_sq' (hR ▸ hX2) hR0).1
    have hKn : (0 : ℝ) < K * n := by positivity
    have he : -(frobSq W) / ((1 + c1) * ((K : ℝ) - 1)) * sq =
        A / (((K : ℝ) - 1) * (K * n)) * (-((K : ℝ) * n * frobSq W * sq)) := by
      rw [hA]; field_simp

    change ceRisk (logits W H b) = -(frobSq W) / ((1+c1)*((K:ℝ)-1))*sq + cTwo K c1 at equality
    rw [he] at equality
    have coeff : 0 < A / (((K : ℝ)-1)*(K*n)) := by positivity
    have xe : X = -((K:ℝ)*n*frobSq W*sq) := by
      apply le_antisymm _ hlow
      apply (mul_le_mul_iff_right₀ coeff).mp
      linarith only [h1,equality]
    have hnorm : frobSq H = (n:ℝ) * sq ^ 2 * frobSq W := by
      rw [hsq,hbal]
      field_simp
    let T := ∑ k : Fin K, ∑ i : Fin n, ∑ r : Fin d, ((K:ℝ)*H r (k,i)+sq*u k r)^2
    have expand : T = (K:ℝ)^2*frobSq H + (2*K*sq)*X +
        sq^2*(∑ k : Fin K, ∑ i : Fin n, ∑ r : Fin d, u k r ^ 2) := by
      rw [← hHf]
      simp only [T,hX,Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      ring
    have tz : T = 0 := by
      have lower : 0 ≤ T := by dsimp [T]; positivity
      rw [expand, hnorm, xe]
      rw [expand,hnorm,xe] at lower
      nlinarith only [lower, mul_le_mul_of_nonneg_left hU (sq_nonneg sq)]
    have align (k : Fin K) (i : Fin n) (r : Fin d) : (K:ℝ)*H r (k,i) = -sq*u k r := by
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1
        (show (∑ k : Fin K, ∑ i : Fin n, ∑ r : Fin d, ((K:ℝ)*H r (k,i)+sq*u k r)^2) = 0 from tz) k (Finset.mem_univ _)
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hk0 i (Finset.mem_univ _)
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hi0 r (Finset.mem_univ _)
      linarith only [sq_eq_zero_iff.mp hr0]
    have hspos : 0 < sq := Real.sqrt_pos.2 (by positivity)
    have hUeq : (∑ k : Fin K, ∑ i : Fin n, ∑ r : Fin d, u k r ^ 2) =
        n * ((K:ℝ)^2 * frobSq W) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hspos.ne')
      rw [expand,hnorm,xe] at tz
      linarith only [tz]
    have usum : (∑ k : Fin K, ∑ r : Fin d, u k r^2) = (K:ℝ)^2 * frobSq W := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum] at hUeq
      exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) hUeq
    have center (r : Fin d) : ∑ k, W k r = 0 := by
      have ein (a : Fin d) : ∑ k : Fin K, u k a ^ 2 =
          (K : ℝ) ^ 2 * ∑ k, W k a ^ 2 - K * (∑ j, W j a) ^ 2 := by
        simp only [hu,sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      unfold frobSq at usum
      rw [Finset.sum_comm, Finset.sum_comm (f := fun k a => W k a ^ 2)] at usum
      simp only [ein, Finset.sum_sub_distrib, ← Finset.mul_sum] at usum
      have ez : (∑ a, (∑ j, W j a)^2) = 0 := by
        apply mul_left_cancel₀ (by positivity : (K:ℝ) ≠ 0)
        linarith only [usum]
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => sq_nonneg _)).mp ez r (Finset.mem_univ _))
    have alignment (k : Fin K) (i : Fin n) (r : Fin d) : H r (k,i) = sq * W k r := by
      have h := align k i r
      simp only [hu,center,zero_sub,mul_neg,neg_neg] at h
      apply mul_left_cancel₀ (by positivity : (K:ℝ) ≠ 0)
      linarith only [h]
    have means (i : Fin n) : (1/(K:ℝ)) • (∑ j, fun r => H r (j,i)) = 0 := by
      ext r
      simp [Finset.sum_apply, alignment, ← Finset.mul_sum, center]
    let z := logits W H b
    let low := fun (k : Fin K) (i : Fin n) =>
      A * ((∑ j, z j (k,i)) - K * z k (k,i)) / ((K:ℝ)-1) + cTwo K c1
    let slack := fun (k : Fin K) (i : Fin n) => ceLoss (fun j => z j (k,i)) k - low k i
    have nonneg (k i) : 0 ≤ slack k i :=
      sub_nonneg.mpr (cl_main hK _ k c1 hc1).1
    have total : ∑ k, ∑ i, slack k i = 0 := by
      have hav : (∑ k, ∑ i, low k i) = A / ((K:ℝ)-1)*X + (K*n)*cTwo K c1 := by
        rw [← hsumD]
        simp only [low,z,Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        · ring
      simp only [slack, Finset.sum_sub_distrib, hav]
      unfold ceRisk at equality
      change 1/((K:ℝ)*n) * (∑ k, ∑ i, ceLoss (fun j => z j (k,i)) k) = _ at equality
      rw [← xe] at equality
      field_simp [hK1.ne',hKn.ne'] at equality ⊢
      linarith only [equality]
    have sharp (k i) := (cl_main hK (fun j => z j (k,i)) k c1 hc1).2.mp
      (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg k i)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun i _ => nonneg k i)).mp total k
          (Finset.mem_univ _)) i (Finset.mem_univ _)))
    let D := fun (k : Fin K) (i : Fin n) => ((∑ j, z j (k,i))- K*z k (k,i))/((K:ℝ)-1)
    let k₀ : Fin K := ⟨0, by omega⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let T₀ := D k₀ i₀
    have deq (k i) : D k i = T₀ := by
      apply Real.exp_injective
      apply mul_left_cancel₀ hK1.ne'
      apply inv_injective
      exact (sharp k i).2.symm.trans (sharp k₀ i₀).2
    have dsum (k i) : (∑ j, z j (k,i)) - K*z k (k,i) = ((K:ℝ)-1)*T₀ := by
      have h := (div_eq_iff hK1.ne').mp (deq k i)
      simpa only [mul_comm T₀] using h
    change (∑ k, ∑ i, ((∑ j, z j (k,i)) - K*z k (k,i))) = X at hsumD
    simp only [dsum,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsumD
    have tval : T₀ = -(frobSq W / ((K:ℝ)-1))*sq := by
      rw [xe] at hsumD
      field_simp [hK1.ne']
      nlinarith only [mul_left_cancel₀ (by positivity : (K:ℝ)*n ≠ 0)
        (show (K:ℝ)*n*(((K:ℝ)-1)*T₀) = (K:ℝ)*n*(-frobSq W*sq) by linarith only [hsumD])]
    have off (k j : Fin K) (hj : j ≠ k) :
        z j (k,i₀) = z k (k,i₀) + T₀ := by
      have ht := dsum k i₀
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at ht
      rw [Finset.sum_congr rfl (fun l hl => (sharp k i₀).1 l j
        (Finset.ne_of_mem_erase hl) hj)] at ht
      simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ K)] at ht
      apply mul_left_cancel₀ hK1.ne'
      linarith only [ht]
    let b₀ := (∑ j, b j) / (K:ℝ)
    have bsum : (K:ℝ)*b₀ = ∑ j,b j := by dsimp [b₀]; field_simp
    have zsum (k) : ∑ j, z j (k,i₀) = ∑ j, b j := by
      simp only [z,logits,Matrix.mul_apply,Matrix.add_apply,Matrix.of_apply,Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, center]
    have diag (k) : z k (k,i₀) = b₀ - ((K:ℝ)-1)/K*T₀ := by
      have ht := dsum k i₀
      rw [zsum, ← bsum] at ht
      field_simp
      linarith only [ht]
    have zentry (j k) : z j (k,i₀) = b₀ + T₀*(1/(K:ℝ) - if j=k then 1 else 0) := by
      by_cases hj : j=k
      · subst j
        rw [diag]
        simp
        field_simp
        ring
      · rw [off k j hj, diag]
        simp [hj]
        field_simp
        ring
    have bias (j) : b j = b₀ := by
      have rowsum : ∑ k, z j (k,i₀) = (K:ℝ)*b j := by
        simp only [z,logits,Matrix.mul_apply,Matrix.add_apply,Matrix.of_apply,
          alignment, Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum,center]
      simp_rw [zentry, mul_sub] at rowsum
      simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at rowsum
      apply mul_left_cancel₀ (by positivity : (K:ℝ) ≠ 0)
      field_simp at rowsum
      linarith only [rowsum]
    have gr (j k) : (W*Wᵀ) j k = frobSq W / ((K:ℝ)-1) *
        ((if j=k then 1 else 0) - 1/(K:ℝ)) := by
      have h := zentry j k
      simp only [z,logits,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,alignment,bias,tval] at h
      have hm : (∑ r, W j r * (sq * W k r)) = sq * (W*Wᵀ) j k := by
        simp [Matrix.mul_apply,Finset.mul_sum,mul_left_comm]
      rw [hm] at h
      apply mul_left_cancel₀ hspos.ne'
      linarith only [h]
    refine ⟨?_, ⟨b₀,funext bias⟩,means,?_,?_,?_⟩
    · intro k l
      congr 1
      have norm (j) : sqNorm (W j) = (W*Wᵀ) j j := by simp [sqNorm,Matrix.mul_apply,pow_two]
      simp [norm,gr]
    · intro k i
      ext r
      exact (alignment k i r).symm
    · ext j k
      simpa [Matrix.one_apply,onesMat] using gr j k
    · exact (sharp k₀ i₀).2.trans (by change _ = _; rw [show (((∑ j, z j (k₀,i₀)) -
        K*z k₀ (k₀,i₀))/((K:ℝ)-1)) = T₀ from rfl,tval])

end NeuralCollapseUFM
