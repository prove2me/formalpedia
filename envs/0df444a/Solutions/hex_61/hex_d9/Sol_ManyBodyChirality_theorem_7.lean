-- Prove2me | solution 1 for ManyBodyChirality.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:15:52.867824+00:00
-- url     : https://prove2.me/submissions/9fedb9b7-b5ed-4c3f-a7a4-b9a32365d829

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

open ManyBodyChirality

/-- `ω_d ^ n` only depends on `n` modulo `d`. -/
private lemma mbc7_omega_zpow_congr (d : ℕ) (hd : 0 < d) (n n' : ℤ)
    (h : (n : ZMod d) = (n' : ZMod d)) : omega d ^ n = omega d ^ n' := by
  have hprim : IsPrimitiveRoot (omega d) d := by
    unfold omega
    exact Complex.isPrimitiveRoot_exp d hd.ne'
  have hne : omega d ≠ 0 := hprim.ne_zero hd.ne'
  have hdvd : (d : ℤ) ∣ n - n' := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub n' n d).mp h.symm
    exact this
  have h1 : omega d ^ (n - n') = 1 := (hprim.zpow_eq_one_iff_dvd _).mpr hdvd
  calc omega d ^ n = omega d ^ (n - n' + n') := by ring_nf
    _ = omega d ^ (n - n') * omega d ^ n' := zpow_add₀ hne _ _
    _ = omega d ^ n' := by rw [h1, one_mul]

/-- Complex conjugation inverts `ω_d`. -/
private lemma mbc7_star_omega_zpow (d : ℕ) (n : ℤ) : star (omega d ^ n) = omega d ^ (-n) := by
  have hconj : star (omega d) = (omega d)⁻¹ := by
    unfold omega
    rw [← Complex.exp_neg]
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    ring
  rw [star_zpow₀, hconj, _root_.inv_zpow']

/-- **Theorem 7 (Stacking even d)** (arXiv:2606.20472v1, p. 68). For `d = 2^m`, the
fourfold stack `ℤ_d^{(1)} ⊠ ℤ_d^{(1)} ⊠ ℤ_d^{(1)} ⊠ ℤ_d^{(1)}` is mirror invariant (every `m ≥ 0`). -/
theorem solution (m : ℕ) :
    (AnyonTheory.piTensor fun _ : Fin 4 => Zkd (2 ^ m) 1).MirrorInvariant := by
  have hd : 0 < 2 ^ m := by positivity
  obtain ⟨a, b, c, e, habce⟩ := Nat.sum_four_squares (2 ^ m - 1)
  set α : ZMod (2 ^ m) := (a : ZMod (2 ^ m))
  set β : ZMod (2 ^ m) := (b : ZMod (2 ^ m))
  set γ : ZMod (2 ^ m) := (c : ZMod (2 ^ m))
  set δ : ZMod (2 ^ m) := (e : ZMod (2 ^ m))
  have hN : α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = -1 := by
    have h1 : ((a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 : ℕ) : ZMod (2 ^ m)) =
        ((2 ^ m - 1 : ℕ) : ZMod (2 ^ m)) := by rw [habce]
    push_cast at h1
    rw [h1, Nat.cast_sub (by omega)]
    simp
  let E : (Fin 4 → ZMod (2 ^ m)) ≃+ (Fin 4 → ZMod (2 ^ m)) :=
    { toFun := fun x => ![α * x 0 - β * x 1 - γ * x 2 - δ * x 3,
                          β * x 0 + α * x 1 - δ * x 2 + γ * x 3,
                          γ * x 0 + δ * x 1 + α * x 2 - β * x 3,
                          δ * x 0 - γ * x 1 + β * x 2 + α * x 3]
      invFun := fun x => ![-(α * x 0 + β * x 1 + γ * x 2 + δ * x 3),
                           -(-β * x 0 + α * x 1 + δ * x 2 - γ * x 3),
                           -(-γ * x 0 - δ * x 1 + α * x 2 + β * x 3),
                           -(-δ * x 0 + γ * x 1 - β * x 2 + α * x 3)]
      left_inv := by
        intro x
        funext i
        fin_cases i <;> simp
        · linear_combination (-x 0) * hN
        · linear_combination (-x 1) * hN
        · linear_combination (-x 2) * hN
        · linear_combination (-x 3) * hN
      right_inv := by
        intro x
        funext i
        fin_cases i <;> simp
        · linear_combination (-x 0) * hN
        · linear_combination (-x 1) * hN
        · linear_combination (-x 2) * hN
        · linear_combination (-x 3) * hN
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp <;> ring }
  refine ⟨E, fun x => ?_⟩
  change Fin 4 → ZMod (2 ^ m) at x
  show star (∏ i : Fin 4, omega (2 ^ m) ^ ((1 : ℤ) * (((E x) i).val : ℤ) ^ 2)) =
    ∏ i : Fin 4, omega (2 ^ m) ^ ((1 : ℤ) * ((x i).val : ℤ) ^ 2)
  have hne : omega (2 ^ m) ≠ 0 := by unfold omega; exact Complex.exp_ne_zero _
  rw [Fin.prod_univ_four, Fin.prod_univ_four, star_mul', star_mul', star_mul',
    mbc7_star_omega_zpow, mbc7_star_omega_zpow, mbc7_star_omega_zpow, mbc7_star_omega_zpow,
    ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne,
    ← zpow_add₀ hne]
  apply mbc7_omega_zpow_congr _ hd
  have hNZ : NeZero (2 ^ m) := ⟨hd.ne'⟩
  have key : ∀ y : ZMod (2 ^ m), ((y.val : ℕ) : ZMod (2 ^ m)) = y := fun y => ZMod.natCast_zmod_val y
  push_cast
  simp only [key]
  simp [E]
  linear_combination (-(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * hN
