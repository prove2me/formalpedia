-- Prove2me | solution 1 for SignSymRat.Hierarchy.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:58.205543+00:00
-- url     : https://prove2.me/submissions/18c369e8-0e3a-4164-8d24-142600bfacd9

import Definitions.hex_53.hex_1a.Def_SignSymRat_Hierarchy_Setting
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial
private noncomputable def polyMap {n : ℕ} (K : Set (Fin n → ℝ)) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => eval x.1 p, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
  map_one' := by ext x; simp
  map_mul' := by intro p q; ext x; simp
  map_zero' := by ext x; simp
  map_add' := by intro p q; ext x; simp
  commutes' := by intro r; ext x; simp

private theorem polyMap_sep {n : ℕ} (K : Set (Fin n → ℝ)) :
    (polyMap K).range.SeparatesPoints := by
  intro x y hxy
  have hi : ∃ i, x.1 i ≠ y.1 i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  obtain ⟨i, hi⟩ := hi
  refine ⟨fun z : K => z.1 i, ⟨polyMap K (X i), ⟨X i, rfl⟩, ?_⟩, hi⟩
  ext z
  simp [polyMap]

private theorem polynomial_approx_below {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (f : K → ℝ) (hf : Continuous f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : K,
      f x - δ ≤ eval x.1 p ∧ eval x.1 p ≤ f x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polyMap K).range (polyMap_sep K) (fun x => f x - δ / 2)
    (hf.sub continuous_const) (δ / 2) (by positivity)
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p, fun x => ?_⟩
  have hx := hg x
  rw [← hp] at hx
  change ‖eval x.1 p - (f x - δ / 2)‖ < δ / 2 at hx
  rw [Real.norm_eq_abs, abs_lt] at hx
  constructor <;> linarith [hx.1, hx.2]

open SignSymRat.Hierarchy

private theorem dual_le_obj {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hA : P.Assumption11) (c : ℝ) (h : Fin N → MvPolynomial (Fin n) ℝ)
    (hh : P.DFeasible c h) (x : Fin n → ℝ) (hx : x ∈ P.K) : c ≤ P.obj x := by
  have hq0 := hA.2 0 x hx
  have h0 := hh.1 x hx
  simp only [map_add, map_mul, map_sub, map_sum, eval_C] at h0
  have h0' : c - (∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (h i)) ≤
      eval x (P.p 0) / eval x (P.q 0) := by
    apply (le_div_iff₀ hq0).2
    nlinarith
  have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (h i)) ≤
      ∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (P.p i) / eval x (P.q i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hineq := hh.2 i (Finset.mem_erase.mp hi).1 x hx
    simp only [map_sub, map_mul] at hineq
    apply (le_div_iff₀ (hA.2 i x hx)).2
    linarith
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i : Fin N => eval x (P.p i) / eval x (P.q i)) (Finset.mem_univ (0 : Fin N))
  dsimp [SRFO.obj]
  linarith

private theorem dual_of_gap {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hA : P.Assumption11) {c d : ℝ} (hcd : c < d)
    (hd : ∀ x ∈ P.K, d ≤ P.obj x) :
    ∃ h : Fin N → MvPolynomial (Fin n) ℝ, P.DFeasible c h := by
  classical
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let δ : ℝ := (d - c) / (N : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hcd) hN
  have happr : ∀ i : Fin N, ∃ h : MvPolynomial (Fin n) ℝ, ∀ x ∈ P.K,
      eval x (P.p i) / eval x (P.q i) - δ ≤ eval x h ∧
      eval x h ≤ eval x (P.p i) / eval x (P.q i) := by
    intro i
    let f : P.K → ℝ := fun x => eval x.1 (P.p i) / eval x.1 (P.q i)
    have hf : Continuous f :=
      ((MvPolynomial.continuous_eval (P.p i)).comp continuous_subtype_val).div
        ((MvPolynomial.continuous_eval (P.q i)).comp continuous_subtype_val)
        (fun x => ne_of_gt (hA.2 i x.1 x.2))
    obtain ⟨h, hh⟩ := polynomial_approx_below P.K hA.1 f hf δ hδ
    exact ⟨h, fun x hx => hh ⟨x, hx⟩⟩
  choose h hh using happr
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin N),
        (eval x (P.p i) / eval x (P.q i) - δ)) ≤
        ∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (h i) := by
      exact Finset.sum_le_sum (fun i _ => (hh i x hx).1)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.univ.erase (0 : Fin N)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show (Finset.univ.erase (0 : Fin N)).card ≤ N from
        (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp))
    have hNd : (N : ℝ) * δ = d - c := by
      dsimp [δ]
      field_simp
    have hbudget : ((Finset.univ.erase (0 : Fin N)).card : ℝ) * δ ≤ d - c := by
      nlinarith [mul_le_mul_of_nonneg_right hcard hδ.le]
    have hsplit := Finset.sum_erase_add Finset.univ
      (fun i : Fin N => eval x (P.p i) / eval x (P.q i)) (Finset.mem_univ (0 : Fin N))
    have hd' := hd x hx
    dsimp [SRFO.obj] at hd'
    have h0 : c - (∑ i ∈ Finset.univ.erase (0 : Fin N), eval x (h i)) ≤
        eval x (P.p 0) / eval x (P.q 0) := by linarith
    have hmul := (le_div_iff₀ (hA.2 0 x hx)).mp h0
    simp only [map_add, map_mul, map_sub, map_sum, eval_C]
    nlinarith
  · intro i hi x hx
    have hmul := (le_div_iff₀ (hA.2 i x hx)).mp (hh i x hx).2
    simp only [map_sub, map_mul]
    linarith

theorem solution {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hA : P.Assumption11) : P.valD = P.rho := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨c, ⟨h, hh⟩, rfl⟩
    apply le_iInf
    intro x
    apply le_iInf
    intro hx
    exact EReal.coe_le_coe (dual_le_obj P hA c h hh x hx)
  · by_contra! h
    obtain ⟨c, hc, hcρ⟩ := EReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨d, hcd, hdρ⟩ := EReal.lt_iff_exists_real_btwn.mp hcρ
    have hd : ∀ x ∈ P.K, d ≤ P.obj x := by
      intro x hx
      apply EReal.coe_le_coe_iff.mp
      exact hdρ.le.trans (iInf_le_of_le x (iInf_le_of_le hx le_rfl))
    obtain ⟨hp, hhp⟩ := dual_of_gap P hA (EReal.coe_lt_coe_iff.mp hcd) hd
    have hcD : (c : EReal) ≤ P.valD := le_sSup ⟨c, ⟨hp, hhp⟩, rfl⟩
    exact (not_le_of_gt hc) hcD
