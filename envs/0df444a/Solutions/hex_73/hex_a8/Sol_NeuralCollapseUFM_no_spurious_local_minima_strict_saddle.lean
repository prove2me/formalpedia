-- Prove2me | solution 1 for NeuralCollapseUFM.no_spurious_local_minima_strict_saddle
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:24:08.749105+00:00
-- url     : https://prove2.me/submissions/fc92c5e3-7456-488b-a4cc-60f8ccc36559

import Mathlib
import Definitions.hex_43.hex_76.Def_NeuralCollapseUFM_Basic

open Matrix Filter Topology

namespace NeuralCollapseUFM

private theorem collapsed {K d n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K ≤ d)
  (lamW lamH lamb : ℝ) (hW : 0 < lamW) (hH : 0 < lamH) (hb : 0 < lamb)
  (x : Params K d n) (hx : IsGlobalMinimizer (objective lamW lamH lamb) x) :
  IsCollapsedSolution lamW lamH lamb x := by
  classical
  obtain ⟨W,H,b⟩ := x
  let m := fun r => (∑ k, W k r) / (K : ℝ)
  let V : Matrix (Fin K) (Fin d) ℝ := Matrix.of fun k r => W k r - m r
  have hcount : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsum (r) : ∑ k, W k r = K * m r := by
    dsimp [m]
    field_simp
  have cv (j : Fin K) (c : Fin K × Fin n) :
      logits V H b j c = logits W H b j c - ∑ r, m r * H r c := by
    simp [logits, Matrix.mul_apply, V, sub_mul, Finset.sum_sub_distrib]
    ring
  have ceq : ceRisk (logits V H b) = ceRisk (logits W H b) := by
    unfold ceRisk ceLoss
    simp_rw [cv, Real.exp_sub, ← Finset.sum_div]
    simp [div_div_div_cancel_right₀]
  have vf : frobSq W = frobSq V + K * sqNorm m := by
    unfold frobSq sqNorm
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => V i j ^ 2)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [V,Matrix.of_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  have centered (r : Fin d) : ∑ k, W k r = 0 := by
    have hv := hx (V,H,b)
    unfold objective at hv
    dsimp only at hv
    rw [ceq, vf] at hv
    have hm : sqNorm m = 0 := by
      have hnon : 0 ≤ sqNorm m := by unfold sqNorm; positivity
      by_contra hnz
      have hpos := mul_pos (mul_pos hW hcount) (hnon.lt_of_ne' hnz)
      nlinarith
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (m j))).1 hm r
      (Finset.mem_univ r)
    rw [hsum]
    have : m r = 0 := by nlinarith
    simp [this]
  let J := (1/(K:ℝ)) • onesMat K
  let P := (1 : Matrix (Fin K) (Fin K) ℝ) - J
  have jt : Jᵀ = J := by ext; rfl
  have jj : J*J = J := by
    ext i j
    simp [J,onesMat,Matrix.mul_apply]
    field_simp
  have proj : P*Pᵀ = P := by
    simp [P, Matrix.sub_mul, Matrix.mul_sub, jt, jj]
  have encode (ρ : ℝ) (hρ : 0 ≤ ρ) :
      ∃ W' : Matrix (Fin K) (Fin d) ℝ, W'*W'ᵀ = (ρ/((K:ℝ)-1)) • P ∧ frobSq W' = ρ := by
    let e := Fin.castLEEmb hd
    let E : Matrix (Fin K) (Fin d) ℝ := Matrix.of fun j r => if r = e j then 1 else 0
    have ee : E*Eᵀ = 1 := by
      ext i j
      simp [E, Matrix.mul_apply, ite_mul, Matrix.one_apply, eq_comm]
    let t := Real.sqrt (ρ/((K:ℝ)-1))
    let V' := t • (P*E)
    have hk : (1:ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    have ts : t*t = ρ/((K:ℝ)-1) := by rw [← sq]; exact Real.sq_sqrt (by positivity)
    have gram : V'*V'ᵀ = (ρ/((K:ℝ)-1)) • P := by
      simp only [V',Matrix.transpose_smul,Matrix.transpose_mul,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,ts,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc E Eᵀ,ee,Matrix.one_mul,proj]
    refine ⟨V',gram,?_⟩
    have ht : frobSq V' = (V'*V'ᵀ).trace := by simp [frobSq,Matrix.trace,Matrix.mul_apply,pow_two]
    rw [ht,gram,Matrix.trace_smul]
    have pTrace : P.trace = (K:ℝ)-1 := by
      simp [P,J, Matrix.trace,onesMat]
      field_simp
    rw [pTrace]
    simp [smul_eq_mul, ne_of_gt (sub_pos.mpr hk)]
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

  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : 0 < (K:ℝ)-1 := by linarith only [hKr]
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hKn : (0:ℝ) < K*n := by positivity
  set sq := Real.sqrt (lamW/(lamH*n)) with hsqd
  have hspos : 0 < sq := Real.sqrt_pos.2 (by positivity)
  have hs2 : sq^2 = lamW/(lamH*n) := Real.sq_sqrt (by positivity)
  set ρ := (frobSq W + lamH/lamW*frobSq H)/2 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; unfold frobSq; positivity
  set c1 := (((K:ℝ)-1)*Real.exp (-(ρ/((K:ℝ)-1))*sq))⁻¹ with hc
  have hc1 : 0 < c1 := by rw [hc]; positivity
  have weighted : lamW*ρ = lamW/2*frobSq W + lamH/2*frobSq H := by rw [hρ]; field_simp
  have normsum : 2*(n:ℝ)*sq^2*ρ = n*sq^2*frobSq W + frobSq H := by
    rw [hs2,hρ]
    field_simp
  obtain ⟨V',vgram,vf'⟩ := encode ρ hρ0
  let H' : Matrix (Fin d) (Fin K × Fin n) ℝ := Matrix.of fun r q => sq*V' q.1 r
  have hfn : frobSq H' = n*sq^2*ρ := by
    rw [← vf']
    unfold frobSq
    simp only [H',Matrix.of_apply,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_pow,← Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm (f := fun (r : Fin d) (k : Fin K) => V' k r ^ 2)]
    ring
  have compLoss : ceRisk (logits V' H' 0) =
      -ρ / ((1+c1)*((K:ℝ)-1))*sq + cTwo K c1 := by
    let z := logits V' H' 0
    let t := ρ / ((K:ℝ)-1) * sq
    have col (j k : Fin K) (i : Fin n) :
        z j (k,i) = t * ((if j=k then 1 else 0) - 1/(K:ℝ)) := by
      have hg := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ => M j k) vgram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        P,J,Matrix.sub_apply, Matrix.one_apply, onesMat, Matrix.of_apply, mul_one] at hg
      change (∑ r, V' j r * (sq * V' k r)) + 0 = _
      simp only [add_zero,mul_left_comm (V' j _ ) sq,← Finset.mul_sum,hg,t]
      ring
    have loss (k : Fin K) (i : Fin n) : ceLoss (fun j => z j (k,i)) k =
        -ρ / ((1+c1)*((K:ℝ)-1))*sq + cTwo K c1 := by
      have sums : (∑ j, z j (k,i)) = 0 := by
        simp only [col,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq',
          Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        <;> ring
      have diff : ((∑ j, z j (k,i)) - K*z k (k,i))/((K:ℝ)-1) = -t := by
        rw [sums,col]
        simp only [ite_true, if_pos rfl]
        field_simp
        <;> simp <;> ring
      have eq := (cl_main hK (fun j => z j (k,i)) k c1 hc1).2.mpr
        ⟨fun j l hj hl => by rw [col,col,if_neg hj,if_neg hl], by rw [diff]; simp [t,hc]⟩
      rw [eq,mul_div_assoc,diff]
      dsimp only [t]
      field_simp [hK1.ne', (show 1+c1 ≠ 0 by positivity)]
      <;> ring
    change ceRisk z = _
    unfold ceRisk
    simp only [loss, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  have leRiskBias : ceRisk (logits W H b) + lamb/2*sqNorm b ≤ -ρ/((1+c1)*((K:ℝ)-1))*sq+cTwo K c1 := by
    have cmp := hx (V',H',0)
    unfold objective at cmp
    dsimp only at cmp
    rw [compLoss,hfn,vf'] at cmp
    have zeroB : sqNorm (0 : Fin K → ℝ) = 0 := by simp [sqNorm]
    rw [zeroB] at cmp
    have hreg : lamH * (n*sq^2) = lamW := by rw [hs2]; field_simp
    linarith only [cmp,weighted,congrArg (fun t : ℝ => t*ρ) hreg]
  have bp : 0 ≤ lamb/2*sqNorm b := by unfold sqNorm; positivity
  have leRisk := (le_add_of_nonneg_right bp).trans leRiskBias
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
  have he : -ρ/((1+c1)*((K:ℝ)-1))*sq =
      A/(((K:ℝ)-1)*(K*n))*(-((K:ℝ)*n*ρ*sq)) := by rw [hA]; field_simp
  rw [he] at leRisk
  have coeff : 0 < A / (((K : ℝ)-1)*(K*n)) := by positivity
  have xle : X ≤ -((K:ℝ)*n*ρ*sq) := by
    apply (mul_le_mul_iff_right₀ coeff).mp
    linarith only [h1,leRisk]
  have uu (k r) : u k r = -(K:ℝ)*W k r := by simp [hu,centered]
  let T := ∑ k : Fin K, ∑ i : Fin n, ∑ r : Fin d, ((K:ℝ)*H r (k,i)+sq*u k r)^2
  have hHf : ∑ k : Fin K, ∑ i : Fin n, ∑ r, H r (k,i)^2 = frobSq H := by
    unfold frobSq; conv_rhs => rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
  have hU : (∑ k : Fin K, ∑ i : Fin n, ∑ r, u k r^2) = n*((K:ℝ)^2*frobSq W) := by
    simp [uu, mul_pow, frobSq, ← Finset.mul_sum]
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
  rw [hU] at expand
  have Tlow : 0 ≤ T := by dsimp [T]; positivity
  have Ts : T = 0 ∧ X = -((K:ℝ)*n*ρ*sq) := by
    have hcoef : 0 < 2*(K:ℝ)*sq := by positivity
    have e : T = (2*K*sq)*(X+K*n*ρ*sq) := by
      linarith only [expand,congrArg (fun t : ℝ => (K:ℝ)^2*t) normsum]
    have xx : 0 ≤ X+K*n*ρ*sq := nonneg_of_mul_nonneg_right (e ▸ Tlow) hcoef
    have xe : X = -((K:ℝ)*n*ρ*sq) := by linarith only [xx,xle]
    exact ⟨by rw [e,xe]; ring,xe⟩
  obtain ⟨tz,xe⟩ := Ts
  have equality : ceRisk (logits W H b) =
      A/(((K:ℝ)-1)*(K*n))*(-((K:ℝ)*n*ρ*sq)) + cTwo K c1 := by
    rw [xe] at h1
    linarith only [h1,leRisk]
  have align (k : Fin K) (i : Fin n) (r : Fin d) : (K:ℝ)*H r (k,i) = -sq*u k r := by
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1
      (show (∑ k : Fin K, ∑ i : Fin n, ∑ r : Fin d, ((K:ℝ)*H r (k,i)+sq*u k r)^2) = 0 from tz) k (Finset.mem_univ _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hk0 i (Finset.mem_univ _)
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hi0 r (Finset.mem_univ _)
    linarith only [sq_eq_zero_iff.mp hr0]
  have alignment (k : Fin K) (i : Fin n) (r : Fin d) : H r (k,i) = sq * W k r := by
    have h := align k i r
    rw [uu] at h
    apply mul_left_cancel₀ hcount.ne'
    linarith only [h]
  have center := centered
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
  let T₀ := -(ρ / ((K:ℝ)-1))*sq
  have deq (k i) : D k i = T₀ := by
    apply Real.exp_injective
    apply mul_left_cancel₀ hK1.ne'
    apply inv_injective
    exact (sharp k i).2.symm
  have dsum (k i) : (∑ j, z j (k,i)) - K*z k (k,i) = ((K:ℝ)-1)*T₀ := by
    have h := (div_eq_iff hK1.ne').mp (deq k i)
    simpa only [mul_comm T₀] using h
  have off (k j : Fin K) (hj : j ≠ k) :
      z j (k,i₀) = z k (k,i₀) + T₀ := by
    have ht := dsum k i₀
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at ht
    rw [Finset.sum_congr rfl (fun l hl => (sharp k i₀).1 l j
      (Finset.ne_of_mem_erase hl) hj)] at ht
    simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ K)] at ht
    apply mul_left_cancel₀ hK1.ne'
    linarith only [ht]
  let b₀ : ℝ := 0
  have bz : sqNorm b = 0 := by
    rw [he, equality] at leRiskBias
    have hz : lamb/2*sqNorm b = 0 := by linarith only [bp,leRiskBias]
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have bias (j) : b j = b₀ := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j))).mp bz j (Finset.mem_univ _))
  have bsum : (K:ℝ)*b₀ = ∑ j,b j := by simp [bias,b₀]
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
  have gr (j k) : (W*Wᵀ) j k = ρ / ((K:ℝ)-1) *
      ((if j=k then 1 else 0) - 1/(K:ℝ)) := by
    have h := zentry j k
    simp only [z,logits,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,alignment,bias,T₀] at h
    have hm : (∑ r, W j r * (sq * W k r)) = sq * (W*Wᵀ) j k := by
      simp [Matrix.mul_apply,Finset.mul_sum,mul_left_comm]
    rw [hm] at h
    apply mul_left_cancel₀ hspos.ne'
    linarith only [h]
  let w := Real.sqrt (sqNorm (W k₀))
  have norm (j) : sqNorm (W j) = ρ / ((K:ℝ)-1)*(1-1/(K:ℝ)) := by
    have h := gr j j
    simpa [sqNorm,Matrix.mul_apply,pow_two] using h
  have w2 : w^2 = ρ / ((K:ℝ)-1)*(1-1/(K:ℝ)) := by
    rw [← norm k₀]
    exact Real.sq_sqrt (by unfold sqNorm; positivity)
  refine ⟨w,b₀,?_,funext bias,Or.inl rfl,?_,means,?_⟩
  · intro k; simp [w,norm]
  · intro k i; ext r; exact alignment k i r
  · unfold etfGram
    rw [smul_smul,w2]
    ext j k
    simp only [Matrix.smul_apply, smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,onesMat,
      Matrix.of_apply,mul_one,gr]
    field_simp

private theorem certificate {K d n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
  (lamW lamH lamb : ℝ) (hW : 0 < lamW) (hH : 0 < lamH) (hb : 0 < lamb)
  (x : Params K d n) (hx : IsCriticalPoint (objective lamW lamH lamb) x)
  (hg : opNorm (ceRiskGrad (logits x.1 x.2.1 x.2.2)) ≤ Real.sqrt (lamW * lamH)) :
  IsGlobalMinimizer (objective lamW lamH lamb) x := by
  classical
  have frobLine {m p : Type} [Fintype m] [Fintype p] (U V : Matrix m p ℝ) (t : ℝ) :
      frobSq (U+t • V) = frobSq U + t*(∑ i, ∑ j, 2*U i j*V i j) + t^2*frobSq V := by
    unfold frobSq
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have tangent (u v : Fin K → ℝ) (k : Fin K) :
      (∑ j, (Real.exp (u j) / (∑ l, Real.exp (u l))) * (v j - u j)) -
        (v k - u k) ≤ ceLoss v k - ceLoss u k := by
    letI : Nonempty (Fin K) := ⟨k⟩
    let p := fun j => Real.exp (u j) / ∑ l, Real.exp (u l)
    have su : 0 < ∑ l, Real.exp (u l) := by positivity
    have sv : 0 < ∑ l, Real.exp (v l) := by positivity
    have ps : ∑ j, p j = 1 := by simp [p, ← Finset.sum_div, su.ne']
    have jensen := strictConvexOn_exp.convexOn.map_sum_le
      (t := Finset.univ) (w := p) (p := fun j => v j - u j)
      (fun j _ => by dsimp [p]; positivity) ps (fun _ _ => Set.mem_univ _)
    have rhs : ∑ j, p j • Real.exp (v j - u j) =
        (∑ l, Real.exp (v l)) / ∑ l, Real.exp (u l) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [p]
      rw [Real.exp_sub]
      field_simp
    rw [rhs] at jensen
    have h := Real.log_le_log (Real.exp_pos _) jensen
    simp only [Real.log_exp, Real.log_div sv.ne' su.ne', smul_eq_mul] at h
    unfold ceLoss
    rw [Real.log_div (Real.exp_ne_zero _) sv.ne', Real.log_div (Real.exp_ne_zero _) su.ne',
      Real.log_exp, Real.log_exp]
    dsimp [p] at h
    linarith only [h]
  let G := ceRiskGrad (logits x.1 x.2.1 x.2.2)
  have bilin (u : Fin K → ℝ) (v : Fin K × Fin n → ℝ) :
      -(lamW / 2 * sqNorm u + lamH / 2 * sqNorm v) ≤ u ⬝ᵥ (G *ᵥ v) := by
    let u' : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 u
    let v' : EuclideanSpace ℝ (Fin K × Fin n) := WithLp.toLp 2 v
    let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    have lower := neg_le_of_abs_le (abs_real_inner_le_norm u' (L v'))
    have bound := L.le_opNorm v'
    have hL : ‖L‖ ≤ Real.sqrt (lamW * lamH) := hg
    have hdot : inner ℝ u' (L v') = u ⬝ᵥ (G *ᵥ v) := by
      simp [L,u',v',PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [hdot] at lower
    have hu : ‖u'‖^2 = sqNorm u := EuclideanSpace.real_norm_sq_eq _
    have hv : ‖v'‖^2 = sqNorm v := EuclideanSpace.real_norm_sq_eq _
    apply le_trans _ lower
    have hprod : ‖u'‖ * ‖L v'‖ ≤ ‖u'‖ * (Real.sqrt (lamW * lamH) * ‖v'‖) := by
      gcongr
      exact bound.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    rw [Real.sqrt_mul hW.le] at hprod
    rw [← hu, ← hv]
    nlinarith only [hprod, sq_nonneg (Real.sqrt lamW * ‖u'‖ - Real.sqrt lamH * ‖v'‖),
      congrArg (fun q : ℝ => q * ‖u'‖ ^ 2) (Real.sq_sqrt hW.le),
      congrArg (fun q : ℝ => q * ‖v'‖ ^ 2) (Real.sq_sqrt hH.le)]
  let Z := logits x.1 x.2.1 x.2.2
  let P : Matrix (Fin K) (Fin K × Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun T => ∑ k, ∑ i, ∑ j, G j (k,i) * T j (k,i)
      map_add' := by intro T S; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro t T; simp [Finset.mul_sum, mul_left_comm, smul_eq_mul] }
  have supporting (T : Matrix (Fin K) (Fin K × Fin n) ℝ) :
      ceRisk Z + P (T - Z) ≤ ceRisk T := by
    let w : ℝ := 1 / ((K:ℝ) * n)
    have hn' : 0 < n := by omega
    have hk' : 0 < K := by omega
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have col (k : Fin K) (i : Fin n) :
        ceLoss (fun j => Z j (k,i)) k * w +
        (∑ j, G j (k,i) * (T - Z) j (k,i)) ≤ ceLoss (fun j => T j (k,i)) k * w := by
      have t := mul_le_mul_of_nonneg_left
        (tangent (fun j => Z j (k,i)) (fun j => T j (k,i)) k) hw
      have hG (j) : G j (k,i) = w * (Real.exp (Z j (k,i)) / (∑ l, Real.exp (Z l (k,i))) -
          (if j = k then 1 else 0)) := rfl
      simp_rw [hG, Matrix.sub_apply, mul_assoc, sub_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith only [t]
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => col k i
    simpa [ceRisk,P,w, Finset.sum_add_distrib, Finset.mul_sum, mul_comm] using h
  intro y
  let A := y.1 - x.1
  let B := y.2.1 - x.2.1
  let c := y.2.2 - x.2.2
  let Δ : Params K d n := (A,B,c)
  let linZ := A * x.2.1 + x.1 * B + Matrix.of (fun j (_ : Fin K × Fin n) => c j)
  have logitsPath (t : ℝ) :
      logits (x.1 + t • A) (x.2.1 + t • B) (x.2.2 + t • c) - Z =
        t • linZ + t^2 • (A * B) := by
    ext j q
    simp [logits, Z,linZ,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    ring
  let wlin := ∑ i, ∑ j, 2*x.1 i j*A i j
  let hlin := ∑ i, ∑ j, 2*x.2.1 i j*B i j
  let blin := ∑ i, 2*x.2.2 i*c i
  let L := P linZ + lamW/2*wlin + lamH/2*hlin + lamb/2*blin
  let R := P (A*B) + lamW/2*frobSq A + lamH/2*frobSq B + lamb/2*sqNorm c
  let F : Params K d n → ℝ := objective lamW lamH lamb
  have minor (t : ℝ) : F x + t*L + t^2*R ≤ F (x+t • Δ) := by
    have h := supporting (logits (x.1+t • A) (x.2.1+t • B) (x.2.2+t • c))
    rw [logitsPath, map_add, map_smul, map_smul] at h
    change _ + (t * P linZ + t^2 * P (A*B)) ≤ _ at h
    change _ ≤ ceRisk (logits (x.1+t • A) (x.2.1+t • B) (x.2.2+t • c)) + lamW/2*frobSq (x.1+t • A) + lamH/2*frobSq (x.2.1+t • B) +
      lamb/2*sqNorm (x.2.2+t • c)
    rw [frobLine, frobLine]
    have hh : sqNorm (x.2.2+t • c) = sqNorm x.2.2 + t*blin + t^2*sqNorm c  := by
      simp only [sqNorm,blin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hh]
    dsimp only [F,objective,L,R,wlin,hlin,blin]
    dsimp only [Z] at h
    linarith only [h]
  have gapLoc : IsLocalMin (fun t : ℝ => F (x+t • Δ) - (F x + t*L + t^2*R)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using (sub_nonneg.mpr (minor t))
  have poly : HasDerivAt (fun t : ℝ => F x + t*L + t^2*R) L 0 := by
    have derivPoly := ((((hasDerivAt_id (0:ℝ)).mul_const L).const_add (F x)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const R))
    simpa [Pi.add_def] using derivPoly
  have zero := gapLoc.hasDerivAt_eq_zero ((hx Δ).sub poly)
  have lzero : L = 0 := by linarith only [zero]
  have remBound := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    bilin (fun k => A k r) (fun q => B r q))
  have pairSum : P (A*B) = ∑ r, (fun k => A k r) ⬝ᵥ (G *ᵥ fun q => B r q) := by
    let Q := fun (a : Fin K × Fin n) (b : Fin d × Fin K) =>
      G b.2 a * (A b.2 b.1 * B b.1 a)
    calc
      _ = ∑ a : Fin K × Fin n, ∑ b : Fin d × Fin K, Q a b := by
        simp only [P,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Finset.mul_sum,
          Fintype.sum_prod_type,Q]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ b : Fin d × Fin K, ∑ a : Fin K × Fin n, Q a b := Finset.sum_comm
      _ = _ := by
        simp only [Q,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        ring
  have bRem : 0 ≤ R := by
    dsimp only [R]
    rw [pairSum]
    have hA : ∑ r, sqNorm (fun k => A k r) = frobSq A := Finset.sum_comm
    have hB : ∑ r, sqNorm (fun q => B r q) = frobSq B := rfl
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,hA,hB] at remBound
    have bc : 0 ≤ lamb / 2 * sqNorm c := by unfold sqNorm; positivity
    linarith only [remBound,bc]
  have h := minor 1
  have finalPt : x + (1:ℝ) • Δ = y := by
    ext <;> simp [Δ,A,B,c]
  rw [finalPt,lzero] at h
  linarith only [h,bRem]

theorem _root_.solution {K d n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hd : K < d) (lamW lamH lamb : ℝ) (hW : 0 < lamW) (hH : 0 < lamH) (hb : 0 < lamb) :
    (∀ x : Params K d n, IsLocalMin (objective lamW lamH lamb) x →
      IsGlobalMinimizer (objective lamW lamH lamb) x ∧ IsCollapsedSolution lamW lamH lamb x) ∧
    (∀ x : Params K d n, IsCriticalPoint (objective lamW lamH lamb) x →
      ¬ IsLocalMin (objective lamW lamH lamb) x → IsStrictSaddle (objective lamW lamH lamb) x) := by
  classical
  have critical (x : Params K d n) (hl : IsLocalMin (objective lamW lamH lamb) x) :
      IsCriticalPoint (objective lamW lamH lamb) x := by
    intro D
    let f := fun t : ℝ => objective lamW lamH lamb (x + t • D)
    have loc : IsLocalMin f 0 := by
      have h0 : IsLocalMin (objective lamW lamH lamb) (x + (0:ℝ) • D) := by simpa using hl
      exact h0.comp_continuous (g := fun t : ℝ => x + t • D) (by fun_prop)
    letI : Nonempty (Fin K) := ⟨⟨0,by omega⟩⟩
    have df : DifferentiableAt ℝ f 0 := by
      unfold f objective ceRisk ceLoss logits frobSq sqNorm
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop (disch := positivity)
    simpa only [loc.hasDerivAt_eq_zero df.hasDerivAt] using df.hasDerivAt
  have second (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
      (hφ' : DifferentiableAt ℝ (deriv φ) 0) (u v w : ℝ) :
      deriv (deriv fun t : ℝ => φ (t^2) + u + v*t + w*t^2) 0 = 2*deriv φ 0 + 2*w := by
    have dh (t : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have d (t : ℝ) : deriv (fun t : ℝ => φ (t^2) + u + v*t + w*t^2) t =
        deriv φ (t^2)*(2*t) + v + w*(2*t) := by
      have h := (((((hφ (t^2)).hasDerivAt.comp t (dh t)).add_const u).add
        ((hasDerivAt_id t).const_mul v)).add ((dh t).const_mul w)).deriv
      simpa [Pi.add_def] using h
    rw [funext d]
    have h0 : HasDerivAt (fun t : ℝ => deriv φ (t^2)) (deriv (deriv φ) 0 * (2*0)) 0 := by
      have hφ0 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) ((0:ℝ)^2) := by simpa using hφ'.hasDerivAt
      exact HasDerivAt.comp (h₂ := deriv φ) (h := fun t : ℝ => t^2) 0 hφ0 (dh 0)
    have ht : HasDerivAt (fun t : ℝ => 2*t) 2 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul 2
    simpa [Pi.add_def, Pi.mul_def,mul_comm] using (((h0.mul ht).add_const v).add (ht.const_mul w)).deriv
  have lineProduct (W : Matrix (Fin K) (Fin d) ℝ) (H : Matrix (Fin d) (Fin K × Fin n) ℝ)
      (A : Matrix (Fin K) (Fin d) ℝ) (B : Matrix (Fin d) (Fin K × Fin n) ℝ)
      (h₁ : W * B = 0) (h₂ : A * H = 0) (t : ℝ) :
      (W + t • A) * (H + t • B) = W*H + t^2 • (A*B) := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      h₁, h₂, smul_smul, pow_two]
  have testVector (G : Matrix (Fin K) (Fin K × Fin n) ℝ)
      (above : Real.sqrt (lamW*lamH) < opNorm G) :
      ∃ v : EuclideanSpace ℝ (Fin K × Fin n), ‖v‖ = 1 ∧
        Real.sqrt (lamW*lamH) < ‖Matrix.toEuclideanLin G v‖ := by
    let L := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
    have hex : ∃ v, Real.sqrt (lamW*lamH) * ‖v‖ < ‖L v‖ := by
      by_contra! h
      exact above.not_ge (L.opNorm_le_bound (Real.sqrt_nonneg _) h)
    obtain ⟨v,hv⟩ := hex
    have hnz : v ≠ 0 := by rintro rfl; simp at hv
    refine ⟨NormedSpace.normalize v,NormedSpace.norm_normalize hnz,?_⟩
    change _ < ‖L (NormedSpace.normalize v)‖
    rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_eq_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hnz)).mpr hv
  have ceLine (Z M : Matrix (Fin K) (Fin K × Fin n) ℝ) :
      HasDerivAt (fun t : ℝ => ceRisk (Z + t • M))
      (∑ k, ∑ i, ∑ j, ceRiskGrad Z j (k,i) * M j (k,i)) 0 := by
    letI : Nonempty (Fin K) := ⟨⟨0,by omega⟩⟩
    let w : ℝ := 1 / ((K:ℝ)*n)
    let loss := fun (k : Fin K) (i : Fin n) (t : ℝ) =>
      ceLoss (fun j => Z j (k,i) + t*M j (k,i)) k
    let g := fun (k : Fin K) (i : Fin n) =>
      (∑ j, Real.exp (Z j (k,i))*M j (k,i))/(∑ j, Real.exp (Z j (k,i))) - M k (k,i)
    have dl (k i) : HasDerivAt (loss k i) (g k i) 0 := by
      let c := (k,i)
      have dj (j) : HasDerivAt (fun t : ℝ => Z j c + t*M j c) (M j c) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (M j c)).const_add (Z j c)
      have de (j) : HasDerivAt (fun t : ℝ => Real.exp (Z j c + t*M j c))
          (Real.exp (Z j c)*M j c) 0 := by simpa using (dj j).exp
      have den := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => de j)
      have pos (t : ℝ) : 0 < ∑ j, Real.exp (Z j c + t*M j c) := by positivity
      have dh := (den.log (pos 0).ne').sub (dj k)
      have eqf : loss k i = fun t : ℝ => Real.log (∑ j, Real.exp (Z j c + t*M j c)) -
          (Z k c + t*M k c) := by
        funext t
        simp only [loss,ceLoss,c, Real.log_div (Real.exp_ne_zero _) (pos t).ne', Real.log_exp]
        ring
      rw [eqf]
      simpa [g,c,Pi.sub_def] using dh
    have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => dl k i))).const_mul w
    have val : w * (∑ k, ∑ i, g k i) = ∑ k, ∑ i, ∑ j, ceRiskGrad Z j (k,i) * M j (k,i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      simp only [g,ceRiskGrad,Matrix.of_apply, mul_assoc,sub_mul,Finset.sum_sub_distrib,
        ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      dsimp only [w]
      simp [← Finset.mul_sum,Finset.sum_div,div_mul_eq_mul_div]
    rw [← val]
    exact h
  have frobLine {m p : Type} [Fintype m] [Fintype p] (U V : Matrix m p ℝ) (t : ℝ) :
      frobSq (U+t • V) = frobSq U + t*(∑ i, ∑ j, 2*U i j*V i j) + t^2*frobSq V := by
    unfold frobSq
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have common (x : Params K d n) (hx : IsCriticalPoint (objective lamW lamH lamb) x) :
      ∃ a : Fin d → ℝ, a ≠ 0 ∧ x.1 *ᵥ a = 0 ∧ x.2.1ᵀ *ᵥ a = 0 := by
    have hk : LinearMap.ker x.1.mulVecLin ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hd)
    obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have hw : x.1 *ᵥ a = 0 := ha
    refine ⟨a,hne,hw,?_⟩
    ext q
    let E : Matrix (Fin d) (Fin K × Fin n) ℝ := Matrix.of fun r j => if j = q then a r else 0
    have we : x.1 * E = 0 := by
      ext i j
      by_cases hj : j=q
      · simpa [E, Matrix.mul_apply,hj,Matrix.mulVec,dotProduct] using congrFun hw i
      · simp [E,Matrix.mul_apply,hj]
    let l := ∑ r, ∑ j, 2*x.2.1 r j*E r j
    let F := fun t : ℝ => objective lamW lamH lamb (x+t • ((0,E,0) : Params K d n))
    have hF : F = fun t : ℝ => objective lamW lamH lamb x + t*(lamH/2*l) +
        t^2*(lamH/2*frobSq E) := by
      funext t
      simp only [F,objective, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,
        add_zero,logits,Matrix.mul_add,Matrix.mul_smul,we,frobLine,l]
      ring
    have hcrit : HasDerivAt F 0 0 := hx _
    rw [hF] at hcrit
    have poly := ((((hasDerivAt_id (0:ℝ)).mul_const (lamH/2*l)).const_add
      (objective lamW lamH lamb x)).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const (lamH/2*frobSq E)))
    have hl : lamH/2*l = 0 := by
      have hpoly : HasDerivAt (fun t : ℝ => objective lamW lamH lamb x+t*(lamH/2*l) +
          t^2*(lamH/2*frobSq E)) (lamH/2*l) 0 := by simpa [Pi.add_def] using poly
      exact hpoly.unique hcrit
    have hsum : l = 2*((x.2.1ᵀ *ᵥ a) q) := by
      simp [l,E,Matrix.mulVec,dotProduct,mul_ite,Finset.mul_sum,mul_assoc]
    rw [hsum] at hl
    change (x.2.1ᵀ *ᵥ a) q = 0
    rcases mul_eq_zero.mp hl with hf | hf
    · linarith only [hf,hH]
    · linarith only [hf]
  have curvature (x : Params K d n) (above : Real.sqrt (lamW*lamH) <
      opNorm (ceRiskGrad (logits x.1 x.2.1 x.2.2)))
      (hx : IsCriticalPoint (objective lamW lamH lamb) x) :
      HasNegativeCurvature (objective lamW lamH lamb) x ∧
      ¬ IsLocalMin (objective lamW lamH lamb) x := by
    let Z := logits x.1 x.2.1 x.2.2
    let G := ceRiskGrad Z
    obtain ⟨v,hv,hlarge⟩ := testVector G above
    obtain ⟨a,ha,hw,hh⟩ := common x hx
    let u := Matrix.toEuclideanLin G v
    let u₀ := fun k => -(u k)/lamW
    let v₀ := fun c => v c
    let A := Matrix.vecMulVec u₀ a
    let B := Matrix.vecMulVec a v₀
    let D : Params K d n := (A,B,0)
    have wB : x.1 * B = 0 := by simp [B,Matrix.mul_vecMulVec,hw]
    have Ah : A * x.2.1 = 0 := by
      have h' : a ᵥ* x.2.1 = 0 := by simpa only [Matrix.mulVec_transpose] using hh
      rw [show A = Matrix.vecMulVec u₀ a from rfl, Matrix.vecMulVec_mul,h']
      ext; simp [Matrix.vecMulVec_apply]
    have ha0 : 0 < sqNorm a := by
      have non : 0 ≤ sqNorm a := by unfold sqNorm; positivity
      apply non.lt_of_ne'
      intro hz
      apply ha
      ext j
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (a j))).mp hz j (Finset.mem_univ _))
    have au : ∑ k, (u k)^2 = ‖u‖^2 := (EuclideanSpace.real_norm_sq_eq _).symm
    have av : ∑ c, (v c)^2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq,hv]; norm_num 
    have fA : frobSq A = sqNorm a * (‖u‖^2 / lamW^2) := by
      simp only [A,frobSq,Matrix.vecMulVec_apply,u₀,mul_pow,div_pow,neg_sq,← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_div,au,sqNorm]
      ring
    have fB : frobSq B = sqNorm a := by
      simp [B,frobSq,Matrix.vecMulVec_apply,v₀,mul_pow,← Finset.mul_sum,av,sqNorm]
    have ab (k c) : (A*B) k c = u₀ k * (sqNorm a * v c) := by
      simp only [A,B,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_apply,Pi.smul_apply,
        smul_eq_mul,dotProduct,sqNorm,pow_two,v₀]
    let φ := fun t : ℝ => ceRisk (Z+t • (A*B))
    have gM : deriv φ 0 = -(sqNorm a * ‖u‖^2 / lamW) := by
      change deriv (fun t : ℝ => ceRisk (Z+t • (A*B))) 0 = _
      rw [(ceLine Z (A*B)).deriv]
      change (∑ k, ∑ i, ∑ j, G j (k,i)*(A*B) j (k,i)) = _
      have vmap (j) : ∑ c, G j c*v c = u j := rfl
      calc
        _ = ∑ c : Fin K × Fin n, ∑ j, (-(sqNorm a/lamW)) * (u j * (G j c*v c)) := by
          simp only [Fintype.sum_prod_type,ab,u₀]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [Finset.sum_comm]; simp [← Finset.mul_sum,vmap,← sq,au]; ring
    let U := objective lamW lamH lamb x - ceRisk Z
    let L := lamW/2*(∑ i, ∑ j, 2*x.1 i j*A i j) + lamH/2*(∑ i, ∑ j, 2*x.2.1 i j*B i j)
    let Q := lamW/2*frobSq A + lamH/2*frobSq B
    have path : (fun t : ℝ => objective lamW lamH lamb (x+t • D)) =
        fun t => φ (t^2) + U + L*t + Q*t^2 := by
      funext t
      have hp := lineProduct _ _ _ _ wB Ah t
      simp only [D,objective,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_zero,add_zero,φ,U,L,Q,logits,Z, hp,frobLine]
      rw [add_right_comm (x.1*x.2.1) (t^2 • (A*B))]
      ring
    have hdφ : ContDiff ℝ 2 φ := by
      letI : Nonempty (Fin K) := ⟨⟨0,by omega⟩⟩
      unfold φ ceRisk ceLoss
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop (disch := first | positivity | intro z; positivity)
    have curv : 2*deriv φ 0 + 2*Q < 0 := by
      change Real.sqrt (lamW*lamH) < ‖u‖ at hlarge
      have hi : lamW*lamH < ‖u‖^2 :=
        (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hlarge)).mp hlarge
      rw [gM]
      dsimp only [Q]
      rw [fA,fB]
      apply (mul_lt_mul_iff_right₀ hW).mp
      field_simp
      nlinarith only [mul_lt_mul_of_pos_left hi ha0]
    have snd := second φ (hdφ.differentiable (by norm_num)) (hdφ.differentiable_deriv_two 0) U L Q
    constructor
    · exact ⟨D,by rw [path,snd]; exact curv⟩
    · intro hl
      have loc : IsLocalMin (fun t : ℝ => objective lamW lamH lamb (x+t • D)) 0 := by
        have h0 : IsLocalMin (objective lamW lamH lamb) (x+(0:ℝ) • D) := by simpa using hl
        exact h0.comp_continuous (g := fun t : ℝ => x+t • D) (by fun_prop)
      let f := fun t : ℝ => objective lamW lamH lamb (x+t • D)
      have hneg : deriv (deriv f) 0 < 0 := by dsimp only [f]; rw [path,snd]; exact curv
      have hd := critical x hl D
      have mx : IsLocalMax f 0 := isLocalMax_of_deriv_deriv_neg hneg hd.deriv hd.continuousAt
      have heq : f =ᶠ[𝓝 0] (fun _ => f 0) := by
        filter_upwards [mx,loc] with t ht ht'
        exact le_antisymm ht ht'
      have flat := heq.deriv.deriv_eq
      simp at flat
      exact hneg.ne flat
  constructor
  · intro x h
    have hc := critical x h
    have hg : opNorm (ceRiskGrad (logits x.1 x.2.1 x.2.2)) ≤ Real.sqrt (lamW * lamH) := by
      by_contra! ha
      exact (curvature x ha hc).2 h
    have hglobal := certificate hK hn lamW lamH lamb hW hH hb x hc hg
    exact ⟨hglobal,collapsed hK hn hd.le lamW lamH lamb hW hH hb x hglobal⟩
  · intro x hc hnloc
    refine ⟨hc, ?_⟩
    have above : Real.sqrt (lamW*lamH) < opNorm (ceRiskGrad (logits x.1 x.2.1 x.2.2)) := by
      by_contra! hg
      exact hnloc (Filter.Eventually.of_forall (certificate hK hn lamW lamH lamb hW hH hb x hc hg))
    exact (curvature x above hc).1

end NeuralCollapseUFM
