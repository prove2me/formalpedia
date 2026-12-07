-- Prove2me | solution 1 for AffinePSD.Necessity.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T13:58:20.894655+00:00
-- url     : https://prove2.me/submissions/d04bad37-5328-495e-9e10-c1d5d3c7caf4

import Mathlib
import Definitions.hex_d5.hex_d4.Def_AffinePSD_Necessity_Cone

open Matrix

namespace AffinePSD.Necessity

/-- The identity matrix as an element of `Mat d`. -/
def idm (d : ℕ) : Mat d := fun i j => if i = j then 1 else 0

lemma psd_idm_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) : PSD (c • idm d) := by
  have : Matrix.of (c • idm d) = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; simp [idm, Matrix.one_apply]
  unfold PSD; rw [this]; exact Matrix.PosSemidef.one.smul hc

lemma psd_sym_add {d : ℕ} (x : Mat d) :
    PSD (sym x + (∑ i, ∑ j, |sym x i j|) • idm d) := by
  set s := sym x with hs
  set c := ∑ i, ∑ j, |s i j| with hcdef
  have hsym : ∀ i j, s j i = s i j := by
    intro i j; simp only [hs, sym, transpose, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, idm, hsym, eq_comm]
  · have hq : star v ⬝ᵥ Matrix.of (s + c • idm d) *ᵥ v
        = ∑ i, ∑ j, v i * s i j * v j + c * ∑ k, v k * v k := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, idm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    rw [hq]
    set S := ∑ k, v k * v k with hS
    have hle : ∀ i, v i * v i ≤ S := fun i =>
      Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k))
        (Finset.mem_univ i)
    have hterm : ∀ i j, -(|s i j| * S) ≤ v i * s i j * v j := by
      intro i j
      have h1 : |v i * v j| ≤ S := by
        have := two_mul_le_add_sq |v i| |v j|
        rw [abs_mul]
        nlinarith [sq_abs (v i), sq_abs (v j), hle i, hle j]
      have h2 : |v i * s i j * v j| ≤ |s i j| * S := by
        rw [show v i * s i j * v j = s i j * (v i * v j) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      linarith [neg_abs_le (v i * s i j * v j)]
    have hsum : -(c * S) ≤ ∑ i, ∑ j, v i * s i j * v j := by
      rw [hcdef, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => hterm i j
    linarith

lemma exists_decomp {d : ℕ} (x : Mat d) :
    ∃ P N : Mat d, PSD P ∧ PSD N ∧ sym x = P - N :=
  ⟨_, _, psd_sym_add x,
    psd_idm_smul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _),
    by abel⟩

lemma sym_of_psd {d : ℕ} {x : Mat d} (hx : PSD x) : sym x = x := by
  funext i j
  have := congrFun (congrFun hx.1 j) i
  simp only [conjTranspose_apply, star_trivial, Matrix.of_apply] at this
  simp only [sym, transpose, Pi.smul_apply, Pi.add_apply, smul_eq_mul, this]; ring

lemma sym_add {d : ℕ} (x y : Mat d) : sym (x + y) = sym x + sym y := by
  funext i j; simp only [sym, transpose, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

lemma sym_smul {d : ℕ} (c : ℝ) (x : Mat d) : sym (c • x) = c • sym x := by
  funext i j; simp only [sym, transpose, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

lemma psd_zero (d : ℕ) : PSD (0 : Mat d) := by unfold PSD; exact Matrix.PosSemidef.zero

lemma psd_add {d : ℕ} {P Q : Mat d} (hP : PSD P) (hQ : PSD Q) : PSD (P + Q) :=
  Matrix.PosSemidef.add hP hQ

lemma psd_smul {d : ℕ} {c : ℝ} {P : Mat d} (hc : 0 ≤ c) (hP : PSD P) : PSD (c • P) :=
  Matrix.PosSemidef.smul hP hc

section
variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (L : Cone d → V)

omit [AddCommGroup V] [Module ℝ V] in
lemma L_congr {x y : Mat d} (hx : PSD x) (hy : PSD y) (h : x = y) : L ⟨x, hx⟩ = L ⟨y, hy⟩ := by
  subst h; rfl

/-- The extension `x ↦ L(P) - L(N)` for a fixed decomposition `sym x = P - N`. -/
noncomputable def extL (x : Mat d) : V :=
  L ⟨(exists_decomp x).choose, (exists_decomp x).choose_spec.choose_spec.1⟩ -
  L ⟨(exists_decomp x).choose_spec.choose, (exists_decomp x).choose_spec.choose_spec.2.1⟩

variable (hadd : ∀ (x y : Cone d) (h : PSD ((x : Mat d) + (y : Mat d))), L ⟨_, h⟩ = L x + L y)
include hadd

omit [Module ℝ V] in
lemma L_add {P Q : Mat d} (hP : PSD P) (hQ : PSD Q) (h : PSD (P + Q)) :
    L ⟨P + Q, h⟩ = L ⟨P, hP⟩ + L ⟨Q, hQ⟩ := hadd ⟨P, hP⟩ ⟨Q, hQ⟩ h

lemma L_zero : L ⟨0, psd_zero d⟩ = 0 := by
  have h := L_add L hadd (psd_zero d) (psd_zero d) (by rw [add_zero]; exact psd_zero d)
  rw [L_congr L _ (psd_zero d) (add_zero 0)] at h
  simpa using h

lemma L_welldef {P N P' N' : Mat d} (hP : PSD P) (hN : PSD N) (hP' : PSD P') (hN' : PSD N')
    (h : P - N = P' - N') : L ⟨P, hP⟩ - L ⟨N, hN⟩ = L ⟨P', hP'⟩ - L ⟨N', hN'⟩ := by
  have e : P + N' = P' + N := by
    calc P + N' = (P - N) + (N + N') := by abel
      _ = (P' - N') + (N + N') := by rw [h]
      _ = P' + N := by abel
  have h1 := L_add L hadd hP hN' (psd_add hP hN')
  have h2 := L_add L hadd hP' hN (psd_add hP' hN)
  rw [L_congr L _ (psd_add hP' hN) e, h2] at h1
  rw [sub_eq_sub_iff_add_eq_add, h1]

lemma extL_eq (x : Mat d) {P N : Mat d} (hP : PSD P) (hN : PSD N) (h : sym x = P - N) :
    extL L x = L ⟨P, hP⟩ - L ⟨N, hN⟩ :=
  L_welldef L hadd _ _ hP hN ((exists_decomp x).choose_spec.choose_spec.2.2.symm.trans h)

lemma extL_add (x y : Mat d) : extL L (x + y) = extL L x + extL L y := by
  obtain ⟨P, N, hP, hN, h⟩ := exists_decomp x
  obtain ⟨P', N', hP', hN', h'⟩ := exists_decomp y
  rw [extL_eq L hadd x hP hN h, extL_eq L hadd y hP' hN' h',
    extL_eq L hadd (x + y) (psd_add hP hP') (psd_add hN hN')
      (by rw [sym_add, h, h']; abel),
    L_add L hadd hP hP', L_add L hadd hN hN']
  abel

lemma extL_restrict (x : Cone d) : extL L x = L x := by
  rw [extL_eq L hadd x x.2 (psd_zero d) (by rw [sym_of_psd x.2, sub_zero]), L_zero L hadd, sub_zero]

end

end AffinePSD.Necessity

open AffinePSD.Necessity in
theorem solution {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (L : Cone d → V) :
    ((∀ (x y : Cone d) (h : PSD ((x : Mat d) + (y : Mat d))), L ⟨_, h⟩ = L x + L y) →
      ∃ L' : Mat d →+ V, ∀ x : Cone d, L' x = L x) ∧
    ((∀ (x y : Cone d) (c : ℝ), 0 ≤ c → ∀ h : PSD ((x : Mat d) + c • (y : Mat d)),
        L ⟨_, h⟩ = L x + c • L y) →
      ∃ L' : Mat d →ₗ[ℝ] V, ∀ x : Cone d, L' x = L x) := by
  refine ⟨fun hadd => ⟨⟨⟨extL L, ?_⟩, extL_add L hadd⟩, extL_restrict L hadd⟩, fun hhom => ?_⟩
  · have h0 := extL_restrict L hadd ⟨0, psd_zero d⟩
    simpa [L_zero L hadd] using h0
  have hadd : ∀ (x y : Cone d) (h : PSD ((x : Mat d) + (y : Mat d))), L ⟨_, h⟩ = L x + L y := by
    intro x y h
    have := hhom x y 1 zero_le_one (by rw [one_smul]; exact h)
    rw [L_congr L _ h (by rw [one_smul]), one_smul] at this
    exact this
  have hsmul : ∀ {c : ℝ} {P : Mat d} (hc : 0 ≤ c) (hP : PSD P) (h : PSD (c • P)),
      L ⟨c • P, h⟩ = c • L ⟨P, hP⟩ := by
    intro c P hc hP h
    have := hhom ⟨0, psd_zero d⟩ ⟨P, hP⟩ c hc (by rw [zero_add]; exact h)
    rw [L_congr L _ h (zero_add _), L_zero L hadd, zero_add] at this
    exact this
  refine ⟨⟨⟨extL L, extL_add L hadd⟩, fun c x => ?_⟩, extL_restrict L hadd⟩
  obtain ⟨P, N, hP, hN, h⟩ := exists_decomp x
  simp only [RingHom.id_apply]
  rw [extL_eq L hadd x hP hN h]
  rcases le_or_gt 0 c with hc | hc
  · rw [extL_eq L hadd (c • x) (psd_smul hc hP) (psd_smul hc hN) (by rw [sym_smul, h, smul_sub]),
      hsmul hc hP, hsmul hc hN, smul_sub]
  · have hc' : 0 ≤ -c := by linarith
    rw [extL_eq L hadd (c • x) (psd_smul hc' hN) (psd_smul hc' hP)
        (by rw [sym_smul, h, smul_sub, neg_smul, neg_smul]; abel),
      hsmul hc' hN, hsmul hc' hP, smul_sub, neg_smul, neg_smul]
    abel
