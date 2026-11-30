-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Twist.FullRank.tsum_schwartz_fullRank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:58:32.908123+00:00
-- url     : https://prove2.me/submissions/1680c50b-bda4-47e3-8f18-1d5a93f3ca88

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_card_le_of_rows_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}
namespace GlobalTheory.CompanionTheory.Twist.FullRank
theorem _root_.solution (E : Type) [Field E] (R : Subring E) (ι : Type) [Fintype ι]
    [Nonempty ι] (ε : ι → E →+* ℂ) (hprod : ∀ z ∈ R, z ≠ 0 → 1 ≤ ∏ i, ‖ε i z‖)
    (a d n₀ : ℕ) (hn₀ : 0 < n₀) (φ : SchwartzMap (ι → Fin d → Fin a → ℂ) ℂ) :
    ∃ C : ℝ, ∀ A : ι → Matrix (Fin a) (Fin a) ℂ, (∀ i, ‖(A i).det‖ = 1) →
      ∑' γ : {γ : Matrix (Fin d) (Fin a) E // γ.rank = a ∧ ∀ i j, (n₀ : E) * γ i j ∈ R},
        ‖φ (fun i => (γ.1.map (ε i)) * A i)‖ₑ ≤ ENNReal.ofReal C := by
  classical
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  set e : ℕ := Module.finrank ℝ (ι → Fin a → ℂ) * d with he
  set b : ℝ := 1 + 2 * ((n₀ : ℝ) ^ a * a.factorial) with hb
  have hb0 : 0 < b := by positivity
  set M : ℕ := (a + 1) * e with hM
  set Cφ : ℝ := 2 ^ (M + 1) * ((Finset.Iic ((M + 1, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) φ with hCφ
  have hdec : ∀ x, (1 + ‖x‖) ^ (M + 1) * ‖φ x‖ ≤ Cφ := fun x => by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M + 1, 0))
      (k := M + 1) (n := 0) le_rfl le_rfl φ x
  have hC0 : 0 ≤ Cφ := le_trans (by positivity) (hdec 0)
  set Q : ℝ := Cφ * b ^ e * 2 ^ M with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨2 * Q, fun A hA => ?_⟩
  let w : ℕ → ℝ := fun j => Cφ / (2 ^ j) ^ (M + 1)
  let Γ := {γ : Matrix (Fin d) (Fin a) E // γ.rank = a ∧ ∀ i j, (n₀ : E) * γ i j ∈ R}
  let p : ℕ → Γ → Prop := fun j γ => ∀ k, ‖rowMap ε A (γ.1 k)‖ ≤ 2 ^ (j + 1)
  have step1 : ∀ γ : Γ, ‖φ (fun i => (γ.1.map (ε i)) * A i)‖ₑ ≤
      ∑' j, if p j γ then ENNReal.ofReal (w j) else 0 := by
    intro γ
    set y : ι → Fin d → Fin a → ℂ := fun i => (γ.1.map (ε i)) * A i with hy
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := 1 + ‖y‖) (y := (2 : ℝ))
      (by linarith [norm_nonneg y]) one_lt_two
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [if_pos]
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      show ‖φ y‖ ≤ Cφ / (2 ^ j) ^ (M + 1)
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hj1 _) (norm_nonneg _)) (hdec y)
    · intro k
      have h1 : ‖rowMap ε A (γ.1 k)‖ ≤ ‖y‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
        have h2 : rowMap ε A (γ.1 k) i c = y i k c := rfl
        rw [h2]
        exact (norm_le_pi_norm (y i k) c).trans
          ((norm_le_pi_norm (y i) k).trans (norm_le_pi_norm y i))
      linarith
  have step2 : ∀ j, ∑' γ : Γ, (if p j γ then ENNReal.ofReal (w j) else 0) ≤
      ENNReal.ofReal (Q * (1 / 2) ^ j) := by
    intro j
    have hw0 : 0 ≤ w j := by positivity
    have hval : w j * (b * (2 ^ (j + 1) : ℝ) ^ (a + 1)) ^ e = Q * (1 / 2) ^ j := by
      have h1 : (b * (2 ^ (j + 1) : ℝ) ^ (a + 1)) ^ e = b ^ e * 2 ^ M * (2 ^ j) ^ M := by
        rw [mul_pow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        congr 2
        rw [hM]; ring
      have h2 : ((2 : ℝ) ^ j) ^ (M + 1) = (2 ^ j) ^ M * 2 ^ j := pow_succ _ _
      simp only [w]
      rw [h1, h2, hQ, one_div, inv_pow]
      field_simp
    rw [← hval, ENNReal.ofReal_mul hw0, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    refine card_le_of_rows_le R ε hprod hn₀ A hA (one_le_pow₀ one_le_two) _ ?_
    intro γ hγ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨g.2.1, g.2.2, (Finset.mem_filter.1 hg).2⟩
  calc ∑' γ : Γ, ‖φ (fun i => (γ.1.map (ε i)) * A i)‖ₑ
      ≤ ∑' γ : Γ, ∑' j, (if p j γ then ENNReal.ofReal (w j) else 0) :=
        ENNReal.tsum_le_tsum step1
    _ = ∑' j, ∑' γ : Γ, (if p j γ then ENNReal.ofReal (w j) else 0) := ENNReal.tsum_comm
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Q * (1 / 2) ^ j) := ENNReal.tsum_le_tsum step2
    _ = ENNReal.ofReal (∑' j : ℕ, Q * (1 / 2) ^ j) := by
        refine (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ?_).symm
        exact summable_geometric_two.mul_left Q
    _ = ENNReal.ofReal (2 * Q) := by
        rw [tsum_mul_left, tsum_geometric_two, mul_comm]
end GlobalTheory.CompanionTheory.Twist.FullRank
