-- Prove2me | solution 1 for DaviesMFHeis.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:26:22.865138+00:00
-- url     : https://prove2.me/submissions/17bce0a6-945c-4f49-9442-d017d59adc41

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_11.hex_56.Thm_DaviesMFHeis_observation_3_2
import Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4
import Theorems.hex_ea.hex_d6.Thm_DaviesMFHeis_theorem_3_5
import Theorems.hex_48.hex_66.Thm_DaviesMFHeis_theorem_3_9
import Theorems.hex_2d.hex_53.Thm_DaviesMFHeis_theorem_3_11
import Theorems.hex_b3.hex_7a.Thm_DaviesMFHeis_theorem_3_14
import Theorems.hex_67.hex_88.Thm_DaviesMFHeis_theorem_3_21
import Theorems.hex_3a.hex_f8.Thm_DaviesMFHeis_critical_magnetization_gap_upper

/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }

end DaviesMissionPort


namespace DaviesMissionPort
open DaviesMFHeis MFHeisGibbs Matrix
open scoped InnerProductSpace

theorem kmsNormSq_strict {n : ℕ} (β : ℝ) {X : Op n} (hX : X ≠ 0) : 0 < kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hX

/-- A Dirichlet lower bound controls every eigenvalue in the subspace.
The empty subspace contributes the top element to the infimum. -/
theorem lower_minSpec_of_form {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Submodule ℂ (Op n)) {c : ℝ}
    (bound : ∀ X ∈ V, X ≠ 0 → c * kmsNormSq β X ≤ dirichlet β L X) :
    (c : EReal) ≤ minSpecOn L V := by
  apply le_sInf
  rintro _ ⟨z, ⟨X, hx, hn, hz⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have him : (kmsInner β X X).im = 0 := inner_self_im (𝕜 := ℂ) X
  have he : dirichlet β L X = -z.re * kmsNormSq β X := by
    unfold dirichlet
    rw [hz, ← neg_smul]
    change (⟪X, (-z) • X⟫_ℂ).re = _
    rw [inner_smul_right]
    change ((-z) * kmsInner β X X).re = _
    simp [Complex.mul_re, him, kmsNormSq]
  exact (le_of_mul_le_mul_right (he ▸ bound X hx hn) (kmsNormSq_strict β hn))

end DaviesMissionPort


open DaviesMFHeis MFHeisGibbs DaviesMissionPort

private theorem combine_lower {β : ℝ} (hb : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n)
    {b s r p : ℝ} (bs : b ≤ s) (br : b ≤ r) (bp : b ≤ p)
    (hs : (s : EReal) ≤ gapOn (Lloc β n) (Asec n 0))
    (hr : ∀ l : ℕ, 1 ≤ l → l ≤ n → ∀ X ∈ Asec n l, X ≠ 0 →
      r * kmsNormSq β X ≤ dirichlet β (Lloc β n) X)
    (hp : ∀ X ∈ kmsPerp β (commSn n), p * kmsNormSq β X ≤ dirichlet β (Lloc β n) X) :
    (b : EReal) ≤ gap (Lloc β n) := by
  rw [(observation_3_2 β hb n hn).2.2, (observation_3_4 β hb n hn).2]
  refine le_min (le_min ((EReal.coe_le_coe_iff.mpr bs).trans hs) ?_) ?_
  · refine le_iInf fun l ↦ le_iInf fun hl ↦ (EReal.coe_le_coe_iff.mpr br).trans ?_
    exact lower_minSpec_of_form β _ _ (hr l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2)
  · exact (EReal.coe_le_coe_iff.mpr bp).trans (lower_minSpec_of_form β _ _ fun X hX _ ↦ hp X hX)

private theorem min_rate (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    ∃ c > (0 : ℝ), c ≤ a ∧ c ≤ b ∧ c ≤ p :=
  ⟨min a (min b p), lt_min ha (lt_min hb hp), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

theorem solution (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (β < 2 → (c : EReal) ≤ gap (Lloc β n) ∧ gap (Lloc β n) ≤ (C : EReal)) ∧
      (2 < β → ((c / n : ℝ) : EReal) ≤ gap (Lloc β n) ∧
        gap (Lloc β n) ≤ ((C / n : ℝ) : EReal)) ∧
      (β = 2 → ((c / n : ℝ) : EReal) ≤ gap (Lloc β n) ∧
        gap (Lloc β n) ≤ ((C * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal)) := by
  obtain ⟨p, hp, perm⟩ := theorem_3_5 β hβ
  obtain ⟨u, hu, upper⟩ := theorem_3_21
  rcases lt_trichotomy β 2 with hot | crit | cold
  · obtain ⟨a, ha, scalar⟩ := theorem_3_9.1 β hβ hot.ne
    obtain ⟨r, hr, rank⟩ := theorem_3_14
    obtain ⟨c, hc, ca, cr, cp⟩ := min_rate a (r * (2 - β)) p ha (mul_pos hr (sub_pos.mpr hot)) hp
    refine ⟨c, hc, u, hu, fun n hn ↦ ⟨fun _ ↦ ⟨?_, ?_⟩, fun h ↦ (hot.asymm h).elim,
      fun h ↦ (hot.ne h).elim⟩⟩
    · exact combine_lower hβ hn ca cr cp (scalar n hn)
        (fun l hl _ X hX hne ↦ (le_div_iff₀ (kmsNormSq_strict β hne)).mp
          (rank β hβ hot n hn l hl X hX hne)) (perm n hn)
    · obtain ⟨h, h', _⟩ := upper n hn β hβ hot.ne
      exact h.trans (EReal.coe_le_coe_iff.mpr (h' hot))
  · subst β
    obtain ⟨a, ha, scalar⟩ := theorem_3_9.2
    obtain ⟨r, hr, rank⟩ := theorem_3_11
    obtain ⟨c, hc, ca, cr, cp⟩ := min_rate a r p ha hr hp
    refine ⟨c, hc, 3072, by norm_num, fun n hn ↦
      ⟨fun h ↦ (lt_irrefl _ h).elim, fun h ↦ (lt_irrefl _ h).elim, fun _ ↦ ⟨?_, ?_⟩⟩⟩
    · have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : 0 < (n : ℝ) := by linarith
      have hy : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      refine combine_lower hβ hn ?_ (div_le_div_of_nonneg_right cr hn0.le)
        ((div_le_self hc.le h1).trans cp) (scalar n hn)
        (fun l hl hln X hX _ ↦ rank 2 le_rfl n hn l hl hln X hX) (perm n hn)
      rw [div_eq_mul_inv]
      exact mul_le_mul ca hy (inv_nonneg.mpr hn0.le) ha.le
    · rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact
        critical_magnetization_gap_upper n hn
  · obtain ⟨a, ha, scalar⟩ := theorem_3_9.1 β hβ cold.ne'
    obtain ⟨r, hr, rank⟩ := theorem_3_11
    obtain ⟨c, hc, ca, cr, cp⟩ := min_rate a r p ha hr hp
    let C := u * β ^ 2 / (β - 2) ^ 2
    have hC : 0 < C := by dsimp [C]; exact div_pos (mul_pos hu (sq_pos_of_pos (by linarith))) (sq_pos_of_pos (by linarith))
    refine ⟨c, hc, C, hC, fun n hn ↦ ⟨fun h ↦ (cold.asymm h).elim, fun _ ↦ ⟨?_, ?_⟩,
      fun h ↦ (cold.ne' h).elim⟩⟩
    · have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hdiv := div_le_self hc.le h1
      exact combine_lower hβ hn (hdiv.trans ca) (div_le_div_of_nonneg_right cr (Nat.cast_nonneg _))
        (hdiv.trans cp) (scalar n hn) (fun l hl hln X hX _ ↦ rank β cold.le n hn l hl hln X hX) (perm n hn)
    · obtain ⟨h, _, h'⟩ := upper n hn β hβ cold.ne'
      apply h.trans
      apply EReal.coe_le_coe_iff.mpr
      simpa [C, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h' cold
