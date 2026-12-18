-- Prove2me | solution 1 for QaryBPQM.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:16:02.087691+00:00
-- url     : https://prove2.me/submissions/1adc370d-80fc-4aeb-92f1-bc36c4310853

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7
import Theorems.hex_10.hex_e3.Thm_QaryBPQM_lemma_8
import Theorems.hex_47.hex_38.Thm_QaryBPQM_lemma_18
import Theorems.hex_40.hex_9d.Thm_QaryBPQM_lemma_20

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate

namespace L21



lemma log_lower (x : ℝ) (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  set t := (x - 1) / (x + 1) with ht
  have hx1 : 0 < x + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hx1.le
  have ht1 : t < 1 := by rw [ht, div_lt_one hx1]; linarith
  have habs : |t| < 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h1 : 1 + t = 2 * x / (x + 1) := by rw [ht]; field_simp; ring
  have h2 : 1 - t = 2 / (x + 1) := by rw [ht]; field_simp; ring
  have hlog : Real.log (1 + t) - Real.log (1 - t) = Real.log x := by
    rw [← Real.log_div (by rw [h1]; positivity) (by rw [h2]; positivity), h1, h2]
    congr 1
    field_simp
  rw [hlog] at hs
  have := le_hasSum hs 0 (fun j _ => mul_nonneg (by positivity) (pow_nonneg ht0 _))
  norm_num at this
  calc 2 * (x - 1) / (x + 1) = 2 * t := by rw [ht]; ring
    _ ≤ Real.log x := this

lemma phi_bound (q x : ℝ) (hq : 2 ≤ q) (hx0 : 0 ≤ x) (hxq : x ≤ q) :
    (x - 1) ^ 2 ≤ 2 * q * (x * Real.log x - x + 1) := by
  rcases hx0.eq_or_lt with h0 | hpos
  · subst h0
    simp
    linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · set s := Real.sqrt x with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
    have hs1 : s ≤ 1 := by rw [hs]; exact Real.sqrt_le_one.mpr hx1
    have hxs : x = s ^ 2 := (Real.sq_sqrt hpos.le).symm
    have hlog : Real.log x = 2 * Real.log s := by rw [hxs, Real.log_pow]; push_cast; ring
    have hls := Real.one_sub_inv_le_log_of_pos hs0
    have h1 : (s - 1) ^ 2 ≤ x * Real.log x - x + 1 := by
      rw [hlog, hxs]
      have h3 : s ^ 2 * (2 * (1 - s⁻¹)) ≤ s ^ 2 * (2 * Real.log s) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      have e : s ^ 2 * (2 * (1 - s⁻¹)) = 2 * s ^ 2 - 2 * s := by field_simp
      nlinarith
    have h2 : (x - 1) ^ 2 ≤ 4 * (s - 1) ^ 2 := by
      rw [hxs]
      have e : (s ^ 2 - 1) ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 := by ring
      rw [e]
      have h4 : (s + 1) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (s - 1)]
    nlinarith [sq_nonneg (s - 1)]
  · have h := log_lower x hx1.le
    have hx1' : 0 < x + 1 := by linarith
    have h1 : 2 * x * (x - 1) ≤ x * (x + 1) * Real.log x := by
      have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ x * (x + 1))
      rw [show x * (x + 1) * (2 * (x - 1) / (x + 1)) = 2 * x * (x - 1) by field_simp] at this
      linarith
    have h2 : (x - 1) ^ 2 ≤ (x + 1) * (x * Real.log x - x + 1) := by nlinarith
    have hphi : 0 ≤ x * Real.log x - x + 1 := by
      by_contra hneg
      push Not at hneg
      have : (x + 1) * (x * Real.log x - x + 1) < 0 := mul_neg_of_pos_of_neg hx1' hneg
      nlinarith [sq_nonneg (x - 1)]
    have h3 : (x + 1) * (x * Real.log x - x + 1) ≤ 2 * q * (x * Real.log x - x + 1) := by
      apply mul_le_mul_of_nonneg_right _ hphi
      linarith
    linarith

lemma exp_neg_entropy_le {K : Type} [Fintype K] (μ : K → ℝ) (h0 : ∀ j, 0 ≤ μ j)
    (h1 : ∑ j, μ j = 1) :
    Real.exp (-(∑ j, Real.negMulLog (μ j))) ≤ ∑ j, μ j ^ 2 := by
  classical
  set t := Finset.univ.filter (fun j => 0 < μ j) with htdef
  have ht1 : ∑ j ∈ t, μ j = 1 := by
    rw [← h1, htdef, Finset.sum_filter_of_ne]
    intro j _ hj
    exact lt_of_le_of_ne (h0 j) (Ne.symm hj)
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := t) (w := μ) (p := μ)
    (fun j _ => h0 j) ht1 (fun j hj => (Finset.mem_filter.mp hj).2)
  simp only [smul_eq_mul] at hJ
  have e1 : ∑ j ∈ t, μ j * Real.log (μ j) = -(∑ j, Real.negMulLog (μ j)) := by
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [htdef, Finset.sum_filter_of_ne]
    intro j _ hj
    rcases (h0 j).eq_or_lt with h | h
    · exfalso; apply hj; rw [← h]; simp
    · exact h
  have e2 : ∑ j ∈ t, μ j * μ j = ∑ j, μ j ^ 2 := by
    rw [htdef, Finset.sum_filter_of_ne]
    · simp only [sq]
    · intro j _ hj
      rcases (h0 j).eq_or_lt with h | h
      · exfalso; apply hj; rw [← h]; simp
      · exact h
  rw [e1, e2] at hJ
  have hpos : 0 < ∑ j, μ j ^ 2 := by
    by_contra hneg
    push Not at hneg
    have hz : ∀ j, μ j = 0 := by
      intro j
      have h3 : μ j ^ 2 ≤ ∑ j, μ j ^ 2 :=
        Finset.single_le_sum (f := fun j => μ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (μ j), h0 j]
    rw [Finset.sum_eq_zero (fun j _ => hz j)] at h1
    exact zero_ne_one h1
  calc Real.exp (-(∑ j, Real.negMulLog (μ j))) ≤ Real.exp (Real.log (∑ j, μ j ^ 2)) :=
        Real.exp_le_exp.mpr hJ
    _ = ∑ j, μ j ^ 2 := Real.exp_log hpos

lemma rou_eq (q : ℕ) (k : ZMod q) :
    rou q k = Complex.exp (2 * Real.pi * Complex.I / q) ^ k.val := by
  rw [rou, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma prim (q : ℕ) [NeZero q] : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

lemma rou_add (q : ℕ) [NeZero q] (a b : ZMod q) : rou q (a + b) = rou q a * rou q b := by
  rw [rou_eq, rou_eq, rou_eq, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (prim q).pow_eq_one).symm

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by
  rw [rou_eq, ZMod.val_zero, pow_zero]

lemma rou_ne_one (q : ℕ) [NeZero q] (c : ZMod q) (hc : c ≠ 0) : rou q c ≠ 1 := by
  rw [rou_eq]
  intro h
  have hdvd := (prim q).pow_eq_one_iff_dvd c.val |>.mp h
  have hlt := ZMod.val_lt c
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero c).mp h0) hc
    · exact h0
  exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)

/-- the additive character `j ↦ ω^{c j}` -/
noncomputable def qbChar (q : ℕ) [NeZero q] (c : ZMod q) : AddChar (ZMod q) ℂ where
  toFun j := rou q (c * j)
  map_zero_eq_one' := by simp [rou_zero]
  map_add_eq_mul' a b := by rw [mul_add, rou_add]

lemma sum_rou (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ j : ZMod q, rou q (c * j) = if c = 0 then (q : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [rou_zero]
  · have hne : qbChar q c ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (ZMod q) ℂ => χ 1) h
      simp only [qbChar, AddChar.coe_mk, mul_one, AddChar.one_apply] at this
      exact rou_ne_one q c hc this
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [qbChar] using this

lemma rou_conj (q : ℕ) [NeZero q] (a : ZMod q) : conj (rou q a) = rou q (-a) := by
  have h1 : rou q a * rou q (-a) = 1 := by rw [← rou_add, add_neg_cancel, rou_zero]
  have hn : ‖rou q a‖ = 1 := by
    rw [rou, show 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ)
      = ((2 * Real.pi * a.val / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : rou q a * conj (rou q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : rou q a ≠ 0 := by intro h; rw [h] at hn; simp at hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)


/-- Every symmetric PSC has a real eigen list: `λ_m = ‖Σ_b ω^{bm} ψ_b‖² / q`. -/
lemma exists_eigen {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) : ∃ lam : ZMod q → ℝ, HasEigenList ψ lam := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hcirc : ∀ a b, ⟪ψ a, ψ b⟫_ℂ = gram ψ 0 (b - a) := fun a b => hψ.2 a b
  have key : ∀ m : ZMod q, ⟪∑ b, rou q (b * m) • ψ b, ∑ b, rou q (b * m) • ψ b⟫_ℂ =
      (q : ℂ) * eigenList (gram ψ) m := by
    intro m
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, hcirc, rou_conj]
    have h1 : ∀ a b : ZMod q, rou q (-(a * m)) * (rou q (b * m) * gram ψ 0 (b - a)) =
        gram ψ 0 (b - a) * rou q ((b - a) * m) := by
      intro a b
      rw [← mul_assoc, ← rou_add, show -(a * m) + b * m = (b - a) * m by ring]
      ring
    simp_rw [h1]
    have h2 : ∀ a : ZMod q, ∑ b : ZMod q, gram ψ 0 (b - a) * rou q ((b - a) * m) =
        eigenList (gram ψ) m := by
      intro a
      exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
    simp_rw [h2]
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  refine ⟨fun m => ‖∑ b, rou q (b * m) • ψ b‖ ^ 2 / q, fun m => ?_⟩
  have h := key m
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖∑ b, rou q (b * m) • ψ b‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) * eigenList (gram ψ) m := by
    push_cast
    exact h
  show (((‖∑ b, rou q (b * m) • ψ b‖ ^ 2 / q : ℝ)) : ℂ) = eigenList (gram ψ) m
  rw [Complex.ofReal_div, h']
  push_cast
  field_simp


/-- Two-sided fidelity bounds: `(q e^{-I} - 1)/(q-1) ≤ F ≤ 1`. -/
lemma fid_bounds {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) :
    ((q : ℝ) * Real.exp (-holevo (pureChan ψ)) - 1) / ((q : ℝ) - 1) ≤ chanFid (pureChan ψ) ∧
      chanFid (pureChan ψ) ≤ 1 := by
  obtain ⟨lam, hlam⟩ := exists_eigen ψ hψ
  obtain ⟨⟨hl0, hl1⟩, -, -⟩ := (QaryBPQM.lemma_7 hq).2 ψ ψ lam hψ hψ hlam hlam
  obtain ⟨hI, hF⟩ := QaryBPQM.lemma_8 hq ψ lam hψ hlam
  have hP := QaryBPQM.lemma_18 hq ψ lam hψ hlam
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  -- the Gram first row
  set g : ZMod q → ℝ := fun j => ‖gram ψ 0 j‖ with hgdef
  have hcirc : ∀ a b, ⟪ψ a, ψ b⟫_ℂ = gram ψ 0 (b - a) := fun a b => hψ.2 a b
  have hg0 : g 0 = 1 := by
    simp only [hgdef, gram]
    rw [inner_self_eq_norm_sq_to_K, hψ.1 0]
    simp
  have hgnn : ∀ j, 0 ≤ g j := fun j => norm_nonneg _
  have hg1 : ∀ j, g j ≤ 1 := by
    intro j
    simp only [hgdef, gram]
    calc ‖⟪ψ 0, ψ j⟫_ℂ‖ ≤ ‖ψ 0‖ * ‖ψ j‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hψ.1 0, hψ.1 j, one_mul]
  -- Parseval
  have hpars : ∑ j, g j ^ 2 = (1 / (q : ℝ)) * ∑ m, lam m ^ 2 := by
    rw [← hP]
    simp_rw [hcirc]
    have h : ∀ u : ZMod q, ∑ u' : ZMod q, ‖gram ψ 0 (u' - u)‖ ^ 2 = ∑ j, g j ^ 2 := fun u =>
      Fintype.sum_equiv (Equiv.subRight u) _ _ (fun _ => rfl)
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  set S := ∑ j ∈ univ.erase (0 : ZMod q), g j with hS
  set T := ∑ j ∈ univ.erase (0 : ZMod q), g j ^ 2 with hT
  have hST : ∑ j, g j ^ 2 = 1 + T := by
    have h := Finset.add_sum_erase (Finset.univ) (fun j => g j ^ 2) (Finset.mem_univ (0 : ZMod q))
    rw [hg0] at h
    rw [← h, hT]
    norm_num
  have hFS : chanFid (pureChan ψ) = S / ((q : ℝ) - 1) := by
    rw [hF]
    ring
  -- entropy
  set μ : ZMod q → ℝ := fun j => lam j / q with hμ
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => div_nonneg (hl0 j) hqpos.le
  have hμ1 : ∑ j, μ j = 1 := by
    simp only [hμ]
    rw [← Finset.sum_div, hl1]
    field_simp
  have hH : holevo (pureChan ψ) = ∑ j, Real.negMulLog (μ j) := by
    rw [hI]
    rfl
  have hμ2 : ∑ j, μ j ^ 2 = (1 + T) / q := by
    simp only [hμ]
    rw [← hST, hpars]
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    field_simp
  have hjen := exp_neg_entropy_le μ hμ0 hμ1
  rw [← hH, hμ2] at hjen
  have hexp : Real.exp (Real.log q - holevo (pureChan ψ)) ≤ 1 + T := by
    rw [Real.exp_sub, Real.exp_log hqpos, div_eq_mul_inv, ← Real.exp_neg]
    have := mul_le_mul_of_nonneg_left hjen hqpos.le
    rw [mul_div_cancel₀ _ hq0] at this
    linarith
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hgnn j)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hgnn j)
  have hTS : T ≤ S := by
    apply Finset.sum_le_sum
    intro j _
    have := hg1 j
    have := hgnn j
    nlinarith
  have hSq : S ≤ (q : ℝ) - 1 := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ univ.erase (0 : ZMod q)) => hg1 j)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one] at h
    have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hc] at h
    exact h
  have hq' : (q : ℝ) * Real.exp (-holevo (pureChan ψ)) ≤ 1 + T := by
    have := mul_le_mul_of_nonneg_left hjen hqpos.le
    rw [mul_div_cancel₀ _ hq0] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [hFS]
    apply div_le_div_of_nonneg_right _ hq1.le
    linarith
  · rw [hFS, div_le_one hq1]
    exact hSq

end L21

open L21 in
/-- arXiv:2601.21330v1, Lemma 21: limits of the channel fidelity. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ ε > 0, ∃ δ > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (ψ : ZMod q → EuclideanSpace ℂ ι), IsSymPSC ψ →
        holevo (pureChan ψ) < δ → |chanFid (pureChan ψ) - 1| < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (ψ : ZMod q → EuclideanSpace ℂ ι), IsSymPSC ψ →
        Real.log q - holevo (pureChan ψ) < δ → chanFid (pureChan ψ) < ε) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  constructor
  · intro ε hε
    refine ⟨ε * ((q : ℝ) - 1) / q, by positivity, ?_⟩
    intro ι _ _ ψ hψ hH
    obtain ⟨hlo, hhi⟩ := fid_bounds hq ψ hψ
    have hexp : 1 - holevo (pureChan ψ) ≤ Real.exp (-holevo (pureChan ψ)) := by
      have := Real.add_one_le_exp (-holevo (pureChan ψ))
      linarith
    have h1 : 1 - (q : ℝ) * holevo (pureChan ψ) / ((q : ℝ) - 1) ≤ chanFid (pureChan ψ) := by
      refine le_trans ?_ hlo
      have e : 1 - (q : ℝ) * holevo (pureChan ψ) / ((q : ℝ) - 1) =
          (((q : ℝ) - 1) - q * holevo (pureChan ψ)) / ((q : ℝ) - 1) := by
        field_simp
      rw [e, div_le_div_iff_of_pos_right hq1]
      nlinarith [mul_le_mul_of_nonneg_left hexp hqpos.le]
    have h2 : (q : ℝ) * holevo (pureChan ψ) / ((q : ℝ) - 1) < ε := by
      rw [div_lt_iff₀ hq1]
      have := mul_lt_mul_of_pos_left hH hqpos
      calc (q : ℝ) * holevo (pureChan ψ) < q * (ε * ((q : ℝ) - 1) / q) := this
        _ = ε * ((q : ℝ) - 1) := by field_simp
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · intro ε hε
    refine ⟨ε ^ 2 * ((q : ℝ) - 1) / (2 * q), by positivity, ?_⟩
    intro ι _ _ ψ hψ hD
    have hup := (QaryBPQM.lemma_20 hq ψ hψ).2
    refine lt_of_le_of_lt hup ?_
    rw [Real.sqrt_lt' hε]
    calc 2 * (q : ℝ) / ((q : ℝ) - 1) * (Real.log q - holevo (pureChan ψ))
        < 2 * q / ((q : ℝ) - 1) * (ε ^ 2 * ((q : ℝ) - 1) / (2 * q)) :=
          mul_lt_mul_of_pos_left hD (by positivity)
      _ = ε ^ 2 := by field_simp
