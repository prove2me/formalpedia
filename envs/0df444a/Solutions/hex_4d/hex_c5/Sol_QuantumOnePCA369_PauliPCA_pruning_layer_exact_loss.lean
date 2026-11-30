-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pruning_layer_exact_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:24.099351+00:00
-- url     : https://prove2.me/submissions/263c8858-77cc-4f48-b793-dca70cb039bb

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma braket_eq (a b : ι → ℂ) : braket a b = star a ⬝ᵥ b := rfl
lemma ip_eq_inner (a b : ι → ℂ) :
    star a ⬝ᵥ b = inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
lemma normSq2_eq_norm (v : ι → ℂ) :
    normSq2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [normSq2, Complex.normSq_eq_norm_sq]
lemma normSq2_nonneg (v : ι → ℂ) : 0 ≤ normSq2 v := by
  rw [normSq2_eq_norm]; positivity
lemma ip_self (v : ι → ℂ) : star v ⬝ᵥ v = (normSq2 v : ℂ) := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K, normSq2_eq_norm]; push_cast; rfl
lemma norm_mulVec_le (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
lemma norm_ip_le (a b : ι → ℂ) :
    ‖star a ⬝ᵥ b‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ := by
  rw [ip_eq_inner]; exact norm_inner_le_norm _ _
lemma norm_ip_mulVec_le (A : Matrix ι ι ℂ) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖A‖ * (‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
  calc ‖star a ⬝ᵥ (A *ᵥ b)‖ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 (A *ᵥ b) : EuclideanSpace ℂ ι)‖ := norm_ip_le _ _
    _ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ * (‖A‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
        gcongr; exact norm_mulVec_le A b
    _ = _ := by ring
lemma re_ip_mulVec_le (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    |(star u ⬝ᵥ (A *ᵥ u)).re| ≤ ‖A‖ * normSq2 u := by
  rw [normSq2_eq_norm, sq]
  exact (Complex.abs_re_le_norm _).trans (norm_ip_mulVec_le A u u)
lemma ip_herm {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (a b : ι → ℂ) :
    star a ⬝ᵥ (A *ᵥ b) = star (A *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, star_mulVec, hA]
lemma star_ip (a b : ι → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  rw [star_dotProduct, star_star, dotProduct_comm]
lemma trace_eq_rank_of_idem (P : Matrix ι ι ℂ) (h : P * P = P) : P.trace = (P.rank : ℂ) := by
  have hi : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  rfl
lemma psd_cs {N : Matrix ι ι ℂ} (hN : N.PosSemidef) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (N *ᵥ b)‖ ^ 2 ≤ (star a ⬝ᵥ (N *ᵥ a)).re * (star b ⬝ᵥ (N *ᵥ b)).re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have key : ∀ x y : ι → ℂ, star x ⬝ᵥ ((star B * B) *ᵥ y) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
    intro x y
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [key, key, key, ip_self, ip_self]
  simp only [Complex.ofReal_re]
  have := norm_ip_le (B *ᵥ a) (B *ᵥ b)
  rw [normSq2_eq_norm, normSq2_eq_norm]
  calc ‖star (B *ᵥ a) ⬝ᵥ (B *ᵥ b)‖ ^ 2 ≤ (‖(WithLp.toLp 2 (B *ᵥ a) : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 (B *ᵥ b) : EuclideanSpace ℂ ι)‖) ^ 2 := by
        gcongr
    _ = _ := by ring
lemma psd_rayleigh_le_trace {N : Matrix ι ι ℂ} (hN : N.PosSemidef) (v : ι → ℂ) :
    (star v ⬝ᵥ (N *ᵥ v)).re ≤ N.trace.re * normSq2 v := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have key : star v ⬝ᵥ ((star B * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]
  rw [key, ip_self]
  simp only [Complex.ofReal_re]
  have htr : (star B * B).trace.re = ∑ i, ∑ j, Complex.normSq (B i j) := by
    rw [Matrix.trace, Finset.sum_comm]
    simp only [diag, mul_apply, star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
  rw [htr, normSq2, normSq2, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := norm_ip_le (fun j => star (B i j)) v
  have h1 : (B *ᵥ v) i = star (fun j => star (B i j)) ⬝ᵥ v := by
    simp [mulVec, dotProduct]
  rw [h1, Complex.normSq_eq_norm_sq]
  calc ‖star (fun j => star (B i j)) ⬝ᵥ v‖ ^ 2 ≤ (‖(WithLp.toLp 2 (fun j => star (B i j)) : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖) ^ 2 := by gcongr
    _ = normSq2 (fun j => star (B i j)) * normSq2 v := by rw [normSq2_eq_norm, normSq2_eq_norm]; ring
    _ = _ := by simp [normSq2]
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma vmv_mulVec (a b x : ι → ℂ) : vecMulVec a (star b) *ᵥ x = (star b ⬝ᵥ x) • a := by
  ext i; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]
lemma ip_smul_left (c : ℂ) (a b : ι → ℂ) : star (c • a) ⬝ᵥ b = star c * (star a ⬝ᵥ b) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]
lemma ip_smul_right (c : ℂ) (a b : ι → ℂ) : star a ⬝ᵥ (c • b) = c * (star a ⬝ᵥ b) := by
  rw [dotProduct_smul, smul_eq_mul]
lemma normSq2_smul (c : ℂ) (u : ι → ℂ) : normSq2 (c • u) = Complex.normSq c * normSq2 u := by
  simp [normSq2, Complex.normSq_mul, Finset.mul_sum]
lemma rayleigh_smul (S : Matrix ι ι ℂ) (c : ℂ) (u : ι → ℂ) :
    (star (c • u) ⬝ᵥ (S *ᵥ (c • u))).re = Complex.normSq c * (star u ⬝ᵥ (S *ᵥ u)).re := by
  rw [mulVec_smul, ip_smul_left, ip_smul_right, ← mul_assoc, Complex.star_def,
    mul_comm ((starRingEnd ℂ) c), Complex.mul_conj]
  simp
lemma normSq2_eq_zero {u : ι → ℂ} (h : normSq2 u = 0) : u = 0 := by
  rw [normSq2_eq_norm] at h
  have : (WithLp.toLp 2 u : EuclideanSpace ℂ ι) = 0 := by
    rw [← norm_eq_zero]; nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℂ ι)]
  simpa using congrArg WithLp.ofLp this
lemma exists_unit {u : ι → ℂ} (hu : u ≠ 0) :
    ∃ c : ℂ, normSq2 (c • u) = 1 ∧ Complex.normSq c * normSq2 u = 1 := by
  have hpos : 0 < normSq2 u := by
    rcases (normSq2_nonneg u).lt_or_eq with h | h
    · exact h
    · exact absurd (normSq2_eq_zero h.symm) hu
  have h2 : Complex.normSq (((Real.sqrt (normSq2 u))⁻¹ : ℝ) : ℂ) * normSq2 u = 1 := by
    rw [Complex.normSq_ofReal]
    have hs : Real.sqrt (normSq2 u) ^ 2 = normSq2 u := Real.sq_sqrt hpos.le
    have hs0 : 0 < Real.sqrt (normSq2 u) := Real.sqrt_pos.mpr hpos
    field_simp
    nlinarith
  exact ⟨((Real.sqrt (normSq2 u))⁻¹ : ℝ), by rw [normSq2_smul]; exact h2, h2⟩
lemma mulVec_eq_of_mul_comm {A B : Matrix ι ι ℂ} (h : A * B = B * A) (x : ι → ℂ) :
    A *ᵥ (B *ᵥ x) = B *ᵥ (A *ᵥ x) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
lemma psd_of_re {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM (fun x => ?_)
  have him := hM.im_star_dotProduct_mulVec_self x
  rw [Complex.nonneg_iff]
  exact ⟨h x, by simpa using him.symm⟩
lemma trace_re_nonneg_of_psd {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  have := hM.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1
lemma proj_quad {R : Matrix ι ι ℂ} (hRH : Rᴴ = R) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((R * A * R) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (A *ᵥ (R *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ip_herm hRH]
lemma proj_norm {R : Matrix ι ι ℂ} (hRR : R * R = R) (hRH : Rᴴ = R) (x : ι → ℂ) :
    star x ⬝ᵥ (R *ᵥ x) = (normSq2 (R *ᵥ x) : ℂ) := by
  rw [← ip_self]
  have : R *ᵥ x = R *ᵥ (R *ᵥ x) := by rw [mulVec_mulVec, hRR]
  conv_lhs => rw [this]
  rw [ip_herm hRH]
lemma topk_ker_unit {S P ν ξ : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℝ} {k : ℕ}
    (hS : S = (lam : ℂ) • vecMulVec v (star v) + ν + ξ) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hk : 1 ≤ k) (hP : IsTopKProj S P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) (hw1 : normSq2 w = 1) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ ν.trace.re / k + ‖ξ‖ := by
  obtain ⟨⟨hPP, hPH⟩, hrank, hcomm, htop⟩ := hP
  simp only [braket_eq] at htop
  have hSH : Sᴴ = S := by
    rw [hS]
    have h1 : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
      ext i j; simp [vecMulVec, mul_comm]
    simp [conjTranspose_add, conjTranspose_smul, h1, hν.isHermitian.eq, hξ.eq]
  set r := (star w ⬝ᵥ (S *ᵥ w)).re with hr
  have hge : ∀ u, P *ᵥ u = u → r * normSq2 u ≤ (star u ⬝ᵥ (S *ᵥ u)).re := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [normSq2]
    obtain ⟨c, hc1, hc2⟩ := exists_unit hu0
    have hPc : P *ᵥ (c • u) = c • u := by rw [mulVec_smul, hu]
    have := htop (c • u) w hPc hw hc1 hw1
    rw [rayleigh_smul] at this
    have hpos : 0 < normSq2 u := by
      rcases (normSq2_nonneg u).lt_or_eq with h | h
      · exact h
      · exact absurd (normSq2_eq_zero h.symm) hu0
    have hcpos : 0 < Complex.normSq c := by
      by_contra hcn; push Not at hcn
      have : Complex.normSq c = 0 := le_antisymm hcn (Complex.normSq_nonneg c)
      rw [this] at hc2; simp at hc2
    calc r * normSq2 u ≤ Complex.normSq c * (star u ⬝ᵥ (S *ᵥ u)).re * normSq2 u :=
          mul_le_mul_of_nonneg_right (hr ▸ this) hpos.le
      _ = (star u ⬝ᵥ (S *ᵥ u)).re * (Complex.normSq c * normSq2 u) := by ring
      _ = _ := by rw [hc2, mul_one]
  set W := vecMulVec w (star w) with hW
  have hWx : ∀ x, W *ᵥ x = (star w ⬝ᵥ x) • w := fun x => vmv_mulVec w w x
  have hww : star w ⬝ᵥ w = 1 := by rw [ip_self, hw1]; simp
  have hPw' : star w ᵥ* P = 0 := by
    have : star (Pᴴ *ᵥ w) = star w ᵥ* P := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hPH, hw]; simp
  have hPW : P * W = 0 := by rw [hW, mul_vecMulVec, hw]; ext i j; simp [vecMulVec]
  have hWP : W * P = 0 := by rw [hW, vecMulVec_mul, hPw']; ext i j; simp [vecMulVec]
  have hWW : W * W = W := by rw [hW, vecMulVec_mul_vecMulVec, hww, one_smul]
  have hWH : Wᴴ = W := by ext i j; simp [hW, vecMulVec, mul_comm]
  set R1 := P + W with hR1
  have hR1R1 : R1 * R1 = R1 := by
    rw [hR1, add_mul, mul_add, mul_add, hPP, hPW, hWP, hWW]; abel
  have hR1H : R1ᴴ = R1 := by rw [hR1, conjTranspose_add, hPH, hWH]
  have hge1 : ∀ z, R1 *ᵥ z = z → r * normSq2 z ≤ (star z ⬝ᵥ (S *ᵥ z)).re := by
    intro z hz
    set p := P *ᵥ z with hp
    set c := star w ⬝ᵥ z with hc
    have hzdec : z = p + c • w := by
      conv_lhs => rw [← hz]
      rw [hR1, add_mulVec, hWx]
    have hPp : P *ᵥ p = p := by rw [hp, mulVec_mulVec, hPP]
    have hpw : star p ⬝ᵥ w = 0 := by
      rw [hp, ← ip_herm hPH, hw]; simp
    have hwp : star w ⬝ᵥ p = 0 := by rw [← star_ip, hpw]; simp
    have hpSw : star p ⬝ᵥ (S *ᵥ w) = 0 := by
      rw [hp, ← ip_herm hPH, mulVec_eq_of_mul_comm hcomm, hw]; simp
    have hwSp : star w ⬝ᵥ (S *ᵥ p) = 0 := by
      rw [ip_herm hSH, ← star_ip, hpSw]; simp
    have hn : normSq2 z = normSq2 p + Complex.normSq c := by
      have h1 : (normSq2 z : ℂ) = normSq2 p + Complex.normSq c := by
        rw [← ip_self, ← ip_self, hzdec, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, hpw, hwp, hww]
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; push_cast; ring
      exact_mod_cast h1
    have hR : (star z ⬝ᵥ (S *ᵥ z)).re = (star p ⬝ᵥ (S *ᵥ p)).re + Complex.normSq c * r := by
      have h1 : star z ⬝ᵥ (S *ᵥ z) = star p ⬝ᵥ (S *ᵥ p) + (star c * c) * (star w ⬝ᵥ (S *ᵥ w)) := by
        rw [hzdec, mulVec_add, mulVec_smul, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, hpSw, hwSp]
        ring
      rw [h1, Complex.add_re, Complex.star_def, mul_comm ((starRingEnd ℂ) c), Complex.mul_conj, hr]
      simp
    rw [hR, hn]
    have := hge p hPp
    nlinarith [Complex.normSq_nonneg c]
  set y := R1 *ᵥ v with hy
  have hR1y : R1 *ᵥ y = y := by rw [hy, mulVec_mulVec, hR1R1]
  have hR1w : R1 *ᵥ w = w := by rw [hR1, add_mulVec, hw, hWx, hww]; simp
  obtain ⟨e, he1, hR1e, hev⟩ : ∃ e : ι → ℂ, star e ⬝ᵥ e = 1 ∧ R1 *ᵥ e = e ∧ y = (star e ⬝ᵥ v) • e := by
    by_cases hy0 : y = 0
    · refine ⟨w, hww, hR1w, ?_⟩
      have : star w ⬝ᵥ v = 0 := by
        have h' : star w ⬝ᵥ v = star w ⬝ᵥ y := by rw [hy, ip_herm hR1H, hR1w]
        rw [h', hy0]; simp
      rw [this, hy0, zero_smul]
    · obtain ⟨c, hc1, hc2⟩ := exists_unit hy0
      refine ⟨c • y, by rw [ip_self, hc1]; simp, by rw [mulVec_smul, hR1y], ?_⟩
      have hev : star (c • y) ⬝ᵥ v = star c * (normSq2 y : ℂ) := by
        have h1 : star y ⬝ᵥ (R1 *ᵥ v) = star y ⬝ᵥ v := by rw [ip_herm hR1H, hR1y]
        rw [ip_smul_left, ← h1, ← hy, ip_self]
      rw [hev, smul_smul]
      have : star c * (normSq2 y : ℂ) * c = 1 := by
        rw [mul_comm, ← mul_assoc, Complex.star_def, Complex.mul_conj]
        exact_mod_cast hc2
      rw [this, one_smul]
  set E := vecMulVec e (star e) with hE
  have hEx : ∀ x, E *ᵥ x = (star e ⬝ᵥ x) • e := fun x => vmv_mulVec e e x
  have hee' : star e ᵥ* R1 = star e := by
    have : star (R1ᴴ *ᵥ e) = star e ᵥ* R1 := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [← this, hR1H, hR1e]
  have hR1E : R1 * E = E := by rw [hE, mul_vecMulVec, hR1e]
  have hER1 : E * R1 = E := by rw [hE, vecMulVec_mul, hee']
  have hEE : E * E = E := by rw [hE, vecMulVec_mul_vecMulVec, he1, one_smul]
  have hEH : Eᴴ = E := by ext i j; simp [hE, vecMulVec, mul_comm]
  set R' := R1 - E with hR'
  have hR'R' : R' * R' = R' := by
    rw [hR', sub_mul, mul_sub, mul_sub, hR1R1, hR1E, hER1, hEE]; abel
  have hR'H : R'ᴴ = R' := by rw [hR', conjTranspose_sub, hR1H, hEH]
  have hR1R' : R1 * R' = R' := by rw [hR', mul_sub, hR1R1, hR1E]
  have hR'v : R' *ᵥ v = 0 := by rw [hR', sub_mulVec, ← hy, hEx, ← hev, sub_self]
  have htrP : P.trace = (k : ℂ) := by rw [trace_eq_rank_of_idem P hPP, hrank]
  have htrR' : R'.trace = (k : ℂ) := by
    rw [hR', trace_sub, hR1, trace_add, htrP, hW, hE, trace_vecMulVec, trace_vecMulVec,
      dotProduct_comm, hww, dotProduct_comm, he1]; ring
  have hRSR : ((R' * S * R').trace).re ≥ r * k := by
    set M := R' * S * R' - (r : ℂ) • R' with hM
    have hMH : M.IsHermitian := by
      unfold IsHermitian
      rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hR'H, hSH]
      simp [mul_assoc]
    have hMpsd : M.PosSemidef := by
      refine psd_of_re hMH (fun x => ?_)
      have hq : star x ⬝ᵥ (M *ᵥ x) = star (R' *ᵥ x) ⬝ᵥ (S *ᵥ (R' *ᵥ x)) - (r : ℂ) * (normSq2 (R' *ᵥ x) : ℂ) := by
        rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          proj_quad hR'H, proj_norm hR'R' hR'H]
      rw [hq, Complex.sub_re]
      have hz : R1 *ᵥ (R' *ᵥ x) = R' *ᵥ x := by rw [mulVec_mulVec, hR1R']
      have := hge1 _ hz
      have h2 : ((r : ℂ) * (normSq2 (R' *ᵥ x) : ℂ)).re = r * normSq2 (R' *ᵥ x) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2]; linarith
    have := trace_re_nonneg_of_psd hMpsd
    rw [hM, trace_sub, trace_smul, htrR', Complex.sub_re] at this
    simp at this
    linarith
  have hcyc : (R' * S * R').trace = (R' * S).trace := by
    rw [trace_mul_cycle, hR'R']
  have hRv0 : (R' * vecMulVec v (star v)).trace = 0 := by
    rw [mul_vecMulVec, hR'v, trace_vecMulVec]; simp
  have hνbd : ((R' * ν).trace).re ≤ ν.trace.re := by
    have hpsd := hν.conjTranspose_mul_mul_same (1 - R')
    have h0 := trace_re_nonneg_of_psd hpsd
    have heq : ((1 - R')ᴴ * ν * (1 - R')).trace = ν.trace - (R' * ν).trace := by
      rw [trace_mul_cycle, conjTranspose_sub, conjTranspose_one, hR'H]
      have : (1 - R') * (1 - R') = 1 - R' := IsIdempotentElem.one_sub hR'R'
      rw [this, sub_mul, one_mul, trace_sub]
    rw [heq, Complex.sub_re] at h0
    linarith
  have hξbd : ((R' * ξ).trace).re ≤ ‖ξ‖ * k := by
    set M := (‖ξ‖ : ℂ) • R' - R' * ξ * R' with hM
    have hMH : M.IsHermitian := by
      unfold IsHermitian
      rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hR'H, hξ.eq]
      simp [mul_assoc]
    have hMpsd : M.PosSemidef := by
      refine psd_of_re hMH (fun x => ?_)
      have hq : star x ⬝ᵥ (M *ᵥ x) = (‖ξ‖ : ℂ) * (normSq2 (R' *ᵥ x) : ℂ) - star (R' *ᵥ x) ⬝ᵥ (ξ *ᵥ (R' *ᵥ x)) := by
        rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          proj_quad hR'H, proj_norm hR'R' hR'H]
      rw [hq, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      have := re_ip_mulVec_le ξ (R' *ᵥ x)
      have := le_abs_self (star (R' *ᵥ x) ⬝ᵥ (ξ *ᵥ (R' *ᵥ x))).re
      linarith
    have h0 := trace_re_nonneg_of_psd hMpsd
    have hc : (R' * ξ * R').trace = (R' * ξ).trace := by rw [trace_mul_cycle, hR'R']
    rw [hM, trace_sub, trace_smul, htrR', hc, Complex.sub_re] at h0
    simp at h0
    linarith
  have htot : ((R' * S * R').trace).re ≤ ν.trace.re + ‖ξ‖ * k := by
    rw [hcyc, hS, mul_add, mul_add, mul_smul_comm, trace_add, trace_add, trace_smul, hRv0]
    simp only [smul_zero, zero_add, Complex.add_re]
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_add' _ _ _ hkpos.ne', le_div_iff₀ hkpos]
  linarith
lemma normSq2_pos {u : ι → ℂ} (hu : u ≠ 0) : 0 < normSq2 u := by
  rcases (normSq2_nonneg u).lt_or_eq with h | h
  · exact h
  · exact absurd (normSq2_eq_zero h.symm) hu
lemma topk_ker {S P ν ξ : Matrix ι ι ℂ} {v : ι → ℂ} {lam : ℝ} {k : ℕ}
    (hS : S = (lam : ℂ) • vecMulVec v (star v) + ν + ξ) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hk : 1 ≤ k) (hP : IsTopKProj S P k) (w : ι → ℂ) (hw : P *ᵥ w = 0) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ (ν.trace.re / k + ‖ξ‖) * normSq2 w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [normSq2]
  obtain ⟨c, hc1, hc2⟩ := exists_unit hw0
  have hPc : P *ᵥ (c • w) = 0 := by rw [mulVec_smul, hw, smul_zero]
  have h := topk_ker_unit hS hν hξ hk hP (c • w) hPc hc1
  rw [rayleigh_smul] at h
  have hcpos : 0 < Complex.normSq c := by
    by_contra hcn; push Not at hcn
    have : Complex.normSq c = 0 := le_antisymm hcn (Complex.normSq_nonneg c)
    rw [this] at hc2; simp at hc2
  have hpos := normSq2_pos hw0
  have e : (star w ⬝ᵥ (S *ᵥ w)).re = (Complex.normSq c * (star w ⬝ᵥ (S *ᵥ w)).re) * normSq2 w := by
    have : Complex.normSq c * (star w ⬝ᵥ (S *ᵥ w)).re * normSq2 w
        = (star w ⬝ᵥ (S *ᵥ w)).re * (Complex.normSq c * normSq2 w) := by ring
    rw [this, hc2, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h hpos.le
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma rayleigh_diag (d : ι → ℝ) (z : ι → ℂ) (m : ℝ) (hm : ∀ i, d i ≤ m) :
    (star z ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ z)).re ≤ m * normSq2 z := by
  simp only [mulVec_diagonal, dotProduct, Complex.re_sum, normSq2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have : (star z i * ((d i : ℂ) * z i)).re = d i * Complex.normSq (z i) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (hm i) (Complex.normSq_nonneg _)
lemma herm_top [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ (a : ℝ) (φ : ι → ℂ), normSq2 φ = 1 ∧ A *ᵥ φ = (a : ℂ) • φ ∧
      ∀ y, (star y ⬝ᵥ (A *ᵥ y)).re ≤ a * normSq2 y := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  refine ⟨hA.eigenvalues i0, ⇑(hA.eigenvectorBasis i0), ?_, ?_, ?_⟩
  · rw [normSq2_eq_norm]
    simp [(hA.eigenvectorBasis).orthonormal.1 i0]
  · rw [hA.mulVec_eigenvectorBasis i0]
    ext j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  · intro y
    set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
    have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
      conv_lhs => rw [hA.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]; rfl
    set z := star U *ᵥ y with hz
    have hyz : y = U *ᵥ z := by rw [hz, mulVec_mulVec, hUU', one_mulVec]
    have e1 : star y ⬝ᵥ (A *ᵥ y) = star z ⬝ᵥ (diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z) := by
      conv_lhs => rw [hspec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hz, dotProduct_mulVec, star_mulVec,
        star_eq_conjTranspose, conjTranspose_conjTranspose]
    have e2 : normSq2 z = normSq2 y := by
      have h : (normSq2 z : ℂ) = normSq2 y := by
        rw [← ip_self, ← ip_self, hz, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
          conjTranspose_conjTranspose, vecMul_vecMul, ← star_eq_conjTranspose, hUU', vecMul_one]
      exact_mod_cast h
    rw [e1, ← e2]
    exact rayleigh_diag _ z _ (fun i => hi0 i (Finset.mem_univ i))
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma conj_mul_eq (c : ℂ) : star c * c = (Complex.normSq c : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
lemma pyth (a b : ι → ℂ) (h : star a ⬝ᵥ b = 0) : normSq2 (a + b) = normSq2 a + normSq2 b := by
  have h' : star b ⬝ᵥ a = 0 := by rw [← star_ip, h, star_zero]
  have : (normSq2 (a + b) : ℂ) = normSq2 a + normSq2 b := by
    rw [← ip_self, ← ip_self, ← ip_self, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      h, h']; ring
  exact_mod_cast this
lemma off_norm (e y : ι → ℂ) (he : star e ⬝ᵥ e = 1) :
    normSq2 (y - (star e ⬝ᵥ y) • e) = normSq2 y - Complex.normSq (star e ⬝ᵥ y) := by
  set c := star e ⬝ᵥ y with hc
  have hye : star y ⬝ᵥ e = star c := by rw [hc, star_ip]
  have : (normSq2 (y - c • e) : ℂ) = normSq2 y - Complex.normSq c := by
    rw [← ip_self, ← ip_self, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      ip_smul_left, ip_smul_right, ip_smul_right, ip_smul_left, he, hye, ← hc,
      Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    ring
  exact_mod_cast this
lemma off_orth (e y : ι → ℂ) (he : star e ⬝ᵥ e = 1) :
    star e ⬝ᵥ (y - (star e ⬝ᵥ y) • e) = 0 := by
  rw [dotProduct_sub, ip_smul_right, he, mul_one, sub_self]
lemma normSq_ip_comm (a b : ι → ℂ) : Complex.normSq (star a ⬝ᵥ b) = Complex.normSq (star b ⬝ᵥ a) := by
  rw [← star_ip, Complex.star_def, Complex.normSq_conj]
lemma par_le (p q : ι → ℂ) : normSq2 (p + q) ≤ 2 * normSq2 p + 2 * normSq2 q := by
  rw [normSq2_eq_norm, normSq2_eq_norm, normSq2_eq_norm]
  have h := norm_add_le (WithLp.toLp 2 p : EuclideanSpace ℂ ι) (WithLp.toLp 2 q)
  have e : (WithLp.toLp 2 (p + q) : EuclideanSpace ℂ ι) = WithLp.toLp 2 p + WithLp.toLp 2 q := rfl
  rw [e]
  have h0 := norm_nonneg (WithLp.toLp 2 p + WithLp.toLp 2 q : EuclideanSpace ℂ ι)
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 p : EuclideanSpace ℂ ι)‖ - ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖)]
lemma angle_le (ψ φ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : normSq2 φ = 1) (γ : ℂ) :
    1 - Complex.normSq (star φ ⬝ᵥ ψ) ≤ normSq2 (φ - γ • ψ) := by
  set X := star ψ ⬝ᵥ φ with hX
  have e : φ - γ • ψ = (φ - X • ψ) + (X - γ) • ψ := by
    rw [sub_smul]; abel
  have hor : star (φ - X • ψ) ⬝ᵥ ((X - γ) • ψ) = 0 := by
    rw [ip_smul_right, ← star_ip, off_orth ψ φ hψ, star_zero, mul_zero]
  rw [e, pyth _ _ hor, off_norm ψ φ hψ, hφ, normSq2_smul, ← hX, normSq_ip_comm φ ψ, ← hX]
  have h1 : normSq2 ψ = 1 := by
    have : (normSq2 ψ : ℂ) = 1 := by rw [← ip_self, hψ]
    exact_mod_cast this
  rw [h1]
  nlinarith [Complex.normSq_nonneg (X - γ)]
lemma nu_bound {ν : Matrix ι ι ℂ} (hν : ν.PosSemidef) (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hνψ : ν *ᵥ ψ = 0) (y : ι → ℂ) :
    (star y ⬝ᵥ (ν *ᵥ y)).re ≤ ‖ν‖ * (normSq2 y - Complex.normSq (star ψ ⬝ᵥ y)) := by
  set c := star ψ ⬝ᵥ y with hc
  set y' := y - c • ψ with hy'
  have h1 : ν *ᵥ y' = ν *ᵥ y := by rw [hy', mulVec_sub, mulVec_smul, hνψ, smul_zero, sub_zero]
  have h2 : star ψ ⬝ᵥ (ν *ᵥ y) = 0 := by
    rw [ip_herm hν.isHermitian.eq, hνψ]; simp
  have h3 : star y' ⬝ᵥ (ν *ᵥ y') = star y ⬝ᵥ (ν *ᵥ y) := by
    rw [h1, hy', star_sub, sub_dotProduct, ip_smul_left, h2, mul_zero, sub_zero]
  have := re_ip_mulVec_le ν y'
  rw [h3, hy', off_norm ψ y hψ] at this
  exact le_trans (le_abs_self _) this
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
open SPECaux
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
lemma opnorm_le_of (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, normSq2 (A *ᵥ x) ≤ c ^ 2 * normSq2 x) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, toEuclideanCLM_toLp]
  have h1 := h (WithLp.ofLp x)
  rw [normSq2_eq_norm, normSq2_eq_norm] at h1
  have ha := norm_nonneg (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ ι)
  have hb := norm_nonneg (WithLp.toLp 2 (WithLp.ofLp x) : EuclideanSpace ℂ ι)
  refine (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp ?_
  rw [mul_pow]; exact h1
lemma quad_star_mul (B : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((star B * B) *ᵥ x) = (normSq2 (B *ᵥ x) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose, ← star_mulVec, ip_self]
lemma psd_opnorm_le {N : Matrix ι ι ℂ} (hN : N.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, (star x ⬝ᵥ (N *ᵥ x)).re ≤ c * normSq2 x) : ‖N‖ ≤ c := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  have hB : ‖B‖ ≤ Real.sqrt c := by
    refine opnorm_le_of B (Real.sqrt_nonneg c) (fun x => ?_)
    rw [Real.sq_sqrt hc]
    have := h x
    rw [quad_star_mul, Complex.ofReal_re] at this
    exact this
  rw [star_eq_conjTranspose, l2_opNorm_conjTranspose_mul_self]
  calc ‖B‖ * ‖B‖ ≤ Real.sqrt c * Real.sqrt c := mul_self_le_mul_self (norm_nonneg _) hB
    _ = c := Real.mul_self_sqrt hc
lemma normSq2_iso (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (v : κ → ℂ) :
    normSq2 (U *ᵥ v) = normSq2 v := by
  have h : ((normSq2 (U *ᵥ v) : ℝ) : ℂ) = ((normSq2 v : ℝ) : ℂ) := by
    rw [← ip_self, ← ip_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  exact_mod_cast h
lemma proj_pyth {P : Matrix ι ι ℂ} (hPP : P * P = P) (hPH : Pᴴ = P) (x : ι → ℂ) :
    normSq2 x = normSq2 (P *ᵥ x) + normSq2 ((1 - P) *ᵥ x) := by
  have hx : x = P *ᵥ x + (1 - P) *ᵥ x := by rw [sub_mulVec, one_mulVec]; abel
  have hor : star (P *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) = 0 := by
    rw [← ip_herm hPH, mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec, dotProduct_zero]
  conv_lhs => rw [hx]
  exact pyth _ _ hor
lemma iso_proj (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) :
    (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ ∧ (U * Uᴴ)ᴴ = U * Uᴴ := by
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose]
lemma iso_adj_norm (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (x : ι → ℂ) :
    normSq2 (Uᴴ *ᵥ x) + normSq2 ((1 - U * Uᴴ) *ᵥ x) = normSq2 x := by
  obtain ⟨h1, h2⟩ := iso_proj U hU
  rw [proj_pyth h1 h2 x, ← mulVec_mulVec, normSq2_iso U hU]
lemma iso_adj_le (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (x : ι → ℂ) :
    normSq2 (Uᴴ *ᵥ x) ≤ normSq2 x := by
  have := iso_adj_norm U hU x
  have := normSq2_nonneg ((1 - U * Uᴴ) *ᵥ x)
  linarith
lemma ip_adj (E : Matrix ι κ ℂ) (z : ι → ℂ) (w : κ → ℂ) :
    star z ⬝ᵥ (E *ᵥ w) = star (Eᴴ *ᵥ z) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
lemma re_diag_quad (d : ι → ℝ) (c : ι → ℂ) :
    (star c ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ c)).re = ∑ i, d i * Complex.normSq (c i) := by
  simp only [mulVec_diagonal, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
lemma normSq2_eq_sum (c : ι → ℂ) : normSq2 c = ∑ i, Complex.normSq (c i) := rfl
section chooser
variable (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
include hA
lemma ch_EE : ((ch.eig d A).2)ᴴ * (ch.eig d A).2 = 1 := (ch.spec d A hA).1
lemma ch_EE' : (ch.eig d A).2 * ((ch.eig d A).2)ᴴ = 1 :=
  mul_eq_one_comm.mp (ch_EE ch A hA)
lemma ch_quad (z : Fin d → ℂ) :
    (star z ⬝ᵥ (A *ᵥ z)).re = ∑ i, (ch.eig d A).1 i * Complex.normSq ((((ch.eig d A).2)ᴴ *ᵥ z) i) := by
  set E := (ch.eig d A).2
  have hAE : A * E = E * diagonal (fun i => ((ch.eig d A).1 i : ℂ)) := (ch.spec d A hA).2.1
  have hA' : A = E * diagonal (fun i => ((ch.eig d A).1 i : ℂ)) * Eᴴ := by
    rw [← hAE, mul_assoc, ch_EE' ch A hA, mul_one]
  have e : star z ⬝ᵥ (A *ᵥ z) = star (Eᴴ *ᵥ z) ⬝ᵥ
      (diagonal (fun i => ((ch.eig d A).1 i : ℂ)) *ᵥ (Eᴴ *ᵥ z)) := by
    conv_lhs => rw [hA']
    rw [← mulVec_mulVec, ← mulVec_mulVec, ip_adj]
  rw [e, re_diag_quad]
lemma ch_norm (z : Fin d → ℂ) : normSq2 ((((ch.eig d A).2)ᴴ) *ᵥ z) = normSq2 z := by
  refine normSq2_iso _ ?_ z
  rw [conjTranspose_conjTranspose]; exact ch_EE' ch A hA
lemma ch_top (hd : 0 < d) :
    let v : Fin d → ℂ := fun b => (ch.eig d A).2 b ⟨0, hd⟩
    normSq2 v = 1 ∧ A *ᵥ v = (((ch.eig d A).1 ⟨0, hd⟩ : ℝ) : ℂ) • v ∧
      ∀ z, (star z ⬝ᵥ (A *ᵥ z)).re ≤ (ch.eig d A).1 ⟨0, hd⟩ * normSq2 z := by
  intro v
  set E := (ch.eig d A).2
  have hEE := ch_EE ch A hA
  refine ⟨?_, ?_, ?_⟩
  · have h : ((normSq2 v : ℝ) : ℂ) = 1 := by
      rw [← ip_self]
      have := congrFun (congrFun hEE ⟨0, hd⟩) ⟨0, hd⟩
      simpa [mul_apply, dotProduct, v] using this
    exact_mod_cast h
  · have hAE : A * E = E * diagonal (fun i => ((ch.eig d A).1 i : ℂ)) := (ch.spec d A hA).2.1
    ext b
    have := congrFun (congrFun hAE b) ⟨0, hd⟩
    rw [mul_diagonal] at this
    simp only [Pi.smul_apply, smul_eq_mul, v]
    rw [mul_comm, ← this]; rfl
  · intro z
    rw [ch_quad ch A hA, ← ch_norm ch A hA z, normSq2_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _))
    exact (ch.spec d A hA).2.2 (show (⟨0, hd⟩ : Fin d) ≤ i from Nat.zero_le _)
end chooser
end QuantumOnePCA369.PauliPCA.DETaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
open SPECaux
def vsel {d k' : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (hk : k' ≤ d) : Matrix (Fin d) (Fin k') ℂ :=
  fun a b => E a ⟨b.val, lt_of_lt_of_le b.isLt hk⟩
lemma ch_topk (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    {k' : ℕ} (hk1 : 1 ≤ k') (hk : k' ≤ d) :
    (vsel (ch.eig d A).2 hk)ᴴ * vsel (ch.eig d A).2 hk = 1 ∧
    IsTopKProj A (vsel (ch.eig d A).2 hk * (vsel (ch.eig d A).2 hk)ᴴ) k' := by
  set E := (ch.eig d A).2 with hEdef
  set D := (ch.eig d A).1 with hDdef
  set V : Matrix (Fin d) (Fin k') ℂ := vsel E hk with hVdef
  have hV : V = E.submatrix id (Fin.castLE hk) := rfl
  have hEE := ch_EE ch A hA
  have hAE : A * E = E * diagonal (fun i => (D i : ℂ)) := (ch.spec d A hA).2.1
  have hanti : Antitone D := (ch.spec d A hA).2.2
  have hVV : Vᴴ * V = 1 := by
    rw [hV, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hEE,
      submatrix_one _ (Fin.castLE_injective hk)]
  refine ⟨hVV, ?_⟩
  obtain ⟨hPP, hPH⟩ := iso_proj V hVV
  refine ⟨⟨hPP, hPH⟩, ?_, ?_, ?_⟩
  · have htr : (V * Vᴴ).trace = (k' : ℂ) := by
      rw [trace_mul_comm, hVV, trace_one, Fintype.card_fin]
    have := trace_eq_rank_of_idem (V * Vᴴ) hPP
    rw [htr] at this
    exact_mod_cast this.symm
  · set Dk : Matrix (Fin k') (Fin k') ℂ := diagonal (fun b => (D (Fin.castLE hk b) : ℂ)) with hDk
    have hAV : A * V = V * Dk := by
      ext a b
      have := congrFun (congrFun hAE a) (Fin.castLE hk b)
      rw [mul_diagonal] at this
      rw [hDk, mul_diagonal]
      simpa [Matrix.mul_apply, hV] using this
    have hDkH : Dkᴴ = Dk := by
      rw [hDk, diagonal_conjTranspose]; congr 1; funext b; simp
    have hVA : Vᴴ * A = Dk * Vᴴ := by
      have := congrArg conjTranspose hAV
      rw [conjTranspose_mul, conjTranspose_mul, hA.eq, hDkH] at this
      exact this
    rw [Matrix.mul_assoc, hVA, ← Matrix.mul_assoc, ← hAV, Matrix.mul_assoc]
  · intro u w hu hw hu1 hw1
    simp only [braket_eq]
    have hkk : k' - 1 < d := by omega
    set θ := D ⟨k' - 1, hkk⟩
    have hEV : ∀ i : Fin d, k' ≤ i.val → ∀ b, (Eᴴ * V) i b = 0 := by
      intro i hi b
      rw [hV, ← submatrix_id_id Eᴴ, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
      rw [hEE]
      simp only [submatrix_apply, id, one_apply]
      rw [if_neg]
      intro h; rw [Fin.ext_iff] at h; simp at h; omega
    have hc : ∀ i : Fin d, k' ≤ i.val → (Eᴴ *ᵥ u) i = 0 := by
      intro i hi
      have e : Eᴴ *ᵥ u = (Eᴴ * V) *ᵥ (Vᴴ *ᵥ u) := by
        conv_lhs => rw [← hu]
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      rw [e]
      simp only [mulVec, dotProduct, hEV i hi, zero_mul, Finset.sum_const_zero]
    have hu' : θ * normSq2 u ≤ (star u ⬝ᵥ (A *ᵥ u)).re := by
      rw [ch_quad ch A hA, ← ch_norm ch A hA u, normSq2_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : i.val < k'
      · exact mul_le_mul_of_nonneg_right (hanti (show i ≤ ⟨k' - 1, hkk⟩ from by
          show i.val ≤ k' - 1; omega)) (Complex.normSq_nonneg _)
      · push Not at hi
        rw [hc i hi]; simp
    have hVw : Vᴴ *ᵥ w = 0 := by
      have : Vᴴ *ᵥ ((V * Vᴴ) *ᵥ w) = Vᴴ *ᵥ w := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
      rw [← this, hw, mulVec_zero]
    have hc' : ∀ i : Fin d, i.val < k' → (Eᴴ *ᵥ w) i = 0 := by
      intro i hi
      have := congrFun hVw ⟨i.val, hi⟩
      simpa [mulVec, dotProduct, hV, conjTranspose_apply] using this
    have hw' : (star w ⬝ᵥ (A *ᵥ w)).re ≤ θ * normSq2 w := by
      rw [ch_quad ch A hA, ← ch_norm ch A hA w, normSq2_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : i.val < k'
      · rw [hc' i hi]; simp
      · push Not at hi
        exact mul_le_mul_of_nonneg_right (hanti (show (⟨k' - 1, hkk⟩ : Fin d) ≤ i from by
          show k' - 1 ≤ i.val; omega)) (Complex.normSq_nonneg _)
    rw [hu1] at hu'; rw [hw1] at hw'
    linarith
end QuantumOnePCA369.PauliPCA.DETaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
lemma cons_apply_mk {j : ℕ} (b : ZMod 2) (y : Bits j) (m : ℕ) (hm : m < j + 1) :
    (Fin.cons b y : Bits (j + 1)) ⟨m, hm⟩ = if h : m = 0 then b else y ⟨m - 1, by omega⟩ := by
  cases m with
  | zero => rfl
  | succ m' =>
    rw [dif_neg (by omega)]
    exact Fin.cons_succ (α := fun _ => ZMod 2) b y ⟨m', by omega⟩
lemma join_child {n L L' j : ℕ} (hL : L' = L + 1) (hn : L + (j + 1) = n) (s : Bits L)
    (b : ZMod 2) (y : Bits j) :
    joinBits n s (Fin.cons b y : Bits (j + 1)) = joinBits n (childBits L' s b) y := by
  funext i
  have hi := i.isLt
  simp only [joinBits, childBits]
  by_cases h1 : i.val < L
  · rw [dif_pos h1, dif_pos (by omega), dif_pos h1]
  · rw [dif_neg h1, dif_pos (by omega), cons_apply_mk]
    by_cases h2 : i.val = L
    · rw [dif_pos (by omega), dif_pos (by omega), dif_neg h1]
    · rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp; omega
lemma child_bij (L : ℕ) :
    Function.Bijective (fun p : Bits L × ZMod 2 => (childBits (L + 1) p.1 p.2 : Bits (L + 1))) := by
  constructor
  · rintro ⟨s, b⟩ ⟨s', b'⟩ h
    simp only at h
    have hb := congrFun h ⟨L, by omega⟩
    simp only [childBits, lt_irrefl, dif_neg, not_false_eq_true] at hb
    have hs : s = s' := by
      funext i
      have := congrFun h ⟨i.val, by omega⟩
      simpa [childBits, i.isLt] using this
    rw [hs, hb]
  · intro x
    refine ⟨(fun i => x ⟨i.val, by omega⟩, x ⟨L, by omega⟩), ?_⟩
    funext i
    simp only [childBits]
    split_ifs with h
    · rfl
    · congr 1; ext; simp; omega
lemma sum_child {β : Type} [AddCommMonoid β] {L L' : ℕ} (hL : L' = L + 1) (f : Bits L' → β) :
    ∑ x, f x = ∑ s : Bits L, (f (childBits L' s 0) + f (childBits L' s 1)) := by
  subst hL
  rw [← Fintype.sum_bijective _ (child_bij L) (fun p => f (childBits (L + 1) p.1 p.2)) f
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  exact Fin.sum_univ_two (fun c : Fin 2 => f (childBits (L + 1) s c))
lemma join_bij {ℓ m n : ℕ} (h : ℓ + m = n) :
    Function.Bijective (fun p : Bits ℓ × Bits m => (joinBits n p.1 p.2 : Bits n)) := by
  constructor
  · rintro ⟨s, y⟩ ⟨s', y'⟩ hj
    simp only at hj
    have hs : s = s' := by
      funext i
      have := congrFun hj ⟨i.val, by omega⟩
      simpa [joinBits, i.isLt] using this
    have hy : y = y' := by
      funext i
      have := congrFun hj ⟨ℓ + i.val, by omega⟩
      simpa [joinBits, i.isLt] using this
    rw [hs, hy]
  · intro x
    refine ⟨(fun i => x ⟨i.val, by omega⟩, fun i => x ⟨ℓ + i.val, by omega⟩), ?_⟩
    funext i
    simp only [joinBits]
    split_ifs with h1 h2
    · rfl
    · congr 1; ext; simp; omega
    · exfalso; omega
lemma sum_join {β : Type} [AddCommMonoid β] {ℓ m n : ℕ} (h : ℓ + m = n) (f : Bits n → β) :
    ∑ x, f x = ∑ s : Bits ℓ, ∑ y : Bits m, f (joinBits n s y) := by
  rw [← Fintype.sum_bijective _ (join_bij h) (fun p => f (joinBits n p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]
lemma sum_bits_succ {β : Type} [AddCommMonoid β] {J' : ℕ} (f : Bits (J' + 1) → β) :
    ∑ y, f y = ∑ t : Bits J', (f (Fin.cons 0 t) + f (Fin.cons 1 t)) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Fin.sum_univ_two (fun c : Fin 2 => f (Fin.cons c t))
theorem headBit_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    headBit (Fin.cons c t : Bits (J' + 1)) = c := by
  unfold headBit
  rw [dif_pos (Nat.succ_pos _)]
  rfl
theorem tailBits_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    tailBits J' (Fin.cons c t : Bits (J' + 1)) = t := by
  funext i
  unfold tailBits
  rw [dif_pos (by omega)]
  rfl
def psub {n ℓ m : ℕ} (ψ : Bits n → ℂ) (s : Bits ℓ) : Bits m → ℂ := fun y => ψ (joinBits n s y)
lemma merge_col {j w : ℕ} (U0 U1 : Matrix (Bits j) (Fin w) ℂ) (x : Bits (j + 1) → ℂ)
    (c : Fin (2 * w)) :
    ((mergeU (J := j + 1) (J' := j) U0 U1)ᴴ *ᵥ x) c =
      if h : c.val < w then (U0ᴴ *ᵥ (fun y => x (Fin.cons 0 y))) ⟨c.val, h⟩
      else (U1ᴴ *ᵥ (fun y => x (Fin.cons 1 y))) ⟨c.val - w, by omega⟩ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [mulVec, dotProduct, conjTranspose_apply]
  rw [sum_bits_succ]
  by_cases h : c.val < w
  · rw [dif_pos h]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [mergeU, headBit_cons, tailBits_cons, h, h10]
  · rw [dif_neg h]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [mergeU, headBit_cons, tailBits_cons, h, h10]
lemma merge_norm {j w : ℕ} (U0 U1 : Matrix (Bits j) (Fin w) ℂ) (x : Bits (j + 1) → ℂ) :
    normSq2 ((mergeU (J := j + 1) (J' := j) U0 U1)ᴴ *ᵥ x) =
      normSq2 (U0ᴴ *ᵥ (fun y => x (Fin.cons 0 y))) + normSq2 (U1ᴴ *ᵥ (fun y => x (Fin.cons 1 y))) := by
  unfold normSq2
  simp_rw [merge_col]
  rw [← Fintype.sum_equiv (finCongr (two_mul w)).symm _ _ (fun _ => rfl), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [i.isLt]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
lemma norm_cons {j : ℕ} (x : Bits (j + 1) → ℂ) :
    normSq2 x = normSq2 (fun y => x (Fin.cons 0 y)) + normSq2 (fun y => x (Fin.cons 1 y)) := by
  unfold normSq2
  rw [sum_bits_succ, Finset.sum_add_distrib]
end QuantumOnePCA369.PauliPCA.DETaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix MITMSynthesis
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
open SPECaux
theorem tbind_val {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem tpure_val {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
theorem matMulC_val {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ ℂ)
    (B : Matrix κ μ ℂ) : (matMulC A B).val = A * B := by
  ext i j
  simp [matMulC, tab, sumC, op, Matrix.mul_apply]
noncomputable def Qf {n : ℕ} (ψ : Bits n → ℂ) {L J : ℕ} (x : Σ w : ℕ, Bits L → Matrix (Bits J) (Fin w) ℂ)
    (s : Bits L) : ℝ :=
  normSq2 ((x.2 s)ᴴ *ᵥ (psub ψ s : Bits J → ℂ))
section run
variable (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (rnd : Alg4Rand n k M p)
  (out : Alg4Copy n k M p → Bits n) (ψ : Bits n → ℂ)
lemma Q_zero (s : Bits (n - 0)) :
    Qf ψ (alg4Stages ch n k M p δL rnd out 0).val s = normSq2 (psub ψ s : Bits 0 → ℂ) := by
  show normSq2 ((fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ))ᴴ *ᵥ (psub ψ s : Bits 0 → ℂ)) = _
  unfold normSq2
  rw [Fintype.sum_unique, Fintype.sum_unique]
  simp [mulVec, dotProduct, Matrix.conjTranspose, Matrix.transpose, Matrix.map]
lemma Q_succ_non (j : ℕ) (h : ¬ (j < n ∧ k < 2 ^ (j + 1))) (s : Bits (n - (j + 1))) :
    Qf ψ (alg4Stages ch n k M p δL rnd out (j + 1)).val s =
      normSq2 ((alg4Ut ch n k M p δL rnd out j s)ᴴ *ᵥ (psub ψ s : Bits (j + 1) → ℂ)) := by
  rw [alg4Stages]
  simp only [tbind_val]
  rw [dif_neg h]
  rfl
lemma Q_succ_prune (j : ℕ) (h : j < n ∧ k < 2 ^ (j + 1)) (s : Bits (n - (j + 1))) :
    Qf ψ (alg4Stages ch n k M p δL rnd out (j + 1)).val s =
      normSq2 ((vsel (ch.eig _ (alg4Est ch n k M p δL rnd out j h.1 s)).2 (min_le_right k _))ᴴ *ᵥ
        ((alg4Ut ch n k M p δL rnd out j s)ᴴ *ᵥ (psub ψ s : Bits (j + 1) → ℂ))) := by
  rw [alg4Stages]
  simp only [tbind_val]
  rw [dif_pos h]
  simp only [tbind_val, tpure_val]
  unfold Qf
  simp only [tab, tbind_val, eighC]
  rw [← conjTranspose_conjTranspose (alg4Ut ch n k M p δL rnd out j s), mulVec_mulVec,
    ← conjTranspose_mul, conjTranspose_conjTranspose, ← matMulC_val]
  rfl
lemma width_succ (j : ℕ) :
    (alg4Stages ch n k M p δL rnd out (j + 1)).val.1 =
      if j < n ∧ k < 2 ^ (j + 1) then min k (2 * (alg4Stages ch n k M p δL rnd out j).val.1)
      else 2 * (alg4Stages ch n k M p δL rnd out j).val.1 := by
  rw [alg4Stages]
  simp only [tbind_val]
  split_ifs <;> rfl
lemma width_ge (hk : 1 ≤ k) : ∀ j, min (2 ^ j) k ≤ (alg4Stages ch n k M p δL rnd out j).val.1
  | 0 => by
    show min (2 ^ 0) k ≤ 1
    simp
  | j + 1 => by
    have ih := width_ge hk j
    rw [width_succ]
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    split_ifs with h
    · rw [h2]; omega
    · rw [h2]; omega
lemma width_prune (hk : 1 ≤ k) (j : ℕ) (h : j < n ∧ k < 2 ^ (j + 1)) :
    min k (2 * (alg4St ch n k M p δL rnd out j).1) = k := by
  have := width_ge ch n k M p δL rnd out hk j
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have := h.2
  unfold alg4St
  rw [h2] at this
  omega
lemma ut_norm (j : ℕ) (hj : j < n) (s : Bits (n - (j + 1))) :
    normSq2 ((alg4Ut ch n k M p δL rnd out j s)ᴴ *ᵥ (psub ψ s : Bits (j + 1) → ℂ)) =
      Qf ψ (alg4Stages ch n k M p δL rnd out j).val (childBits (n - j) s 0) +
      Qf ψ (alg4Stages ch n k M p δL rnd out j).val (childBits (n - j) s 1) := by
  unfold alg4Ut
  rw [merge_norm]
  unfold Qf
  have e : ∀ b : ZMod 2, (fun y : Bits j => (psub ψ s : Bits (j + 1) → ℂ) (Fin.cons b y)) =
      (psub ψ (childBits (n - j) s b) : Bits j → ℂ) := by
    intro b; funext y
    unfold psub
    rw [join_child (L' := n - j) (by omega) (by omega)]
  rw [e 0, e 1]
  rfl
lemma psub_norm (j : ℕ) (hj : j < n) (s : Bits (n - (j + 1))) :
    normSq2 (psub ψ s : Bits (j + 1) → ℂ) =
      normSq2 (psub ψ (childBits (n - j) s 0) : Bits j → ℂ) +
      normSq2 (psub ψ (childBits (n - j) s 1) : Bits j → ℂ) := by
  rw [norm_cons]
  have e : ∀ b : ZMod 2, (fun y : Bits j => (psub ψ s : Bits (j + 1) → ℂ) (Fin.cons b y)) =
      (psub ψ (childBits (n - j) s b) : Bits j → ℂ) := by
    intro b; funext y
    unfold psub
    rw [join_child (L' := n - j) (by omega) (by omega)]
  rw [e 0, e 1]
end run
end QuantumOnePCA369.PauliPCA.DETaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
open MITMSynthesis QuantumOnePCA369.PauliPCA Matrix
theorem funCalcC_val (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val = fun i j => ∑ l, (ch.eig d A).2 i l * ((g ((ch.eig d A).1 l) : ℝ) : ℂ) *
      star ((ch.eig d A).2 j l) := rfl
theorem funCalcC_herm (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [funCalcC_val]
  dsimp only
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring
theorem lepskii_val (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : ∃ i0 : ℕ, (lepskii ch d M βmin2 βmax2 δ X).val =
      Matrix.of fun a b => ((M : ℂ))⁻¹ * ∑ m : Fin M, (funCalcC ch (clip (Real.sqrt (↑M * (2 ^ i0 * βmin2) /
      Real.log (4 * ↑d * ↑(lepskiiI βmin2 βmax2) / δ)))) (X (i0 * M + ↑m))).val a b :=
  ⟨_, rfl⟩
theorem avg_herm {d M : ℕ} (Y : Fin M → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ m, (Y m).IsHermitian) :
    (Matrix.of fun a b => ((M : ℂ))⁻¹ * ∑ m : Fin M, Y m a b).IsHermitian := by
  refine Matrix.IsHermitian.ext fun b a => ?_
  simp only [Matrix.of_apply]
  rw [star_mul', star_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun m _ => (hY m).apply b a
theorem lepskii_herm (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : (lepskii ch d M βmin2 βmax2 δ X).val.IsHermitian := by
  obtain ⟨i0, h⟩ := lepskii_val ch d M βmin2 βmax2 δ X
  rw [h]
  exact avg_herm _ fun m => funCalcC_herm ch _ _
theorem alg3Decode_herm (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ) (R : ℕ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (rnd : Fin R → SymF2 m × Bits m)
    (out : Fin R → Bits m → Bits ℓ → Bits n) (s : Bits ℓ) :
    ((alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).val s).IsHermitian := by
  have hX : (alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).val s =
      (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) (δ / 2 ^ ℓ)
        (fun r => if h : r < R then (alg3Rounds n ℓ m k₀ R U rnd out).val ⟨r, h⟩ s else 0)).val := by
    unfold alg3Decode
    simp only [tbind_val]
    simp only [tab, op]
  rw [hX]
  exact lepskii_herm _ _ _ _ _ _ _
theorem iso_entry {ι κ : Type} [Fintype ι] [DecidableEq κ] {U : Matrix ι κ ℂ} (hU : IsIsometry U)
    (i j : κ) : ∑ t, star (U t i) * U t j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hU i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this
theorem mergeU_iso {J' w : ℕ} (U0 U1 : Matrix (Bits J') (Fin w) ℂ) (h0 : IsIsometry U0)
    (h1 : IsIsometry U1) : IsIsometry (mergeU (J := J' + 1) (J' := J') U0 U1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  unfold IsIsometry
  ext a b
  rw [Matrix.mul_apply, sum_bits_succ]
  simp only [Matrix.conjTranspose_apply, mergeU, headBit_cons, tailBits_cons, Matrix.one_apply]
  by_cases ha : a.val < w <;> by_cases hb : b.val < w
  · simp only [ha, hb, dif_pos, if_true, h10, h10.symm, if_false, star_zero, mul_zero, add_zero]
    rw [iso_entry h0]
    simp [Fin.ext_iff]
  · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    rw [if_neg]
    intro hab; exact hb (hab ▸ ha)
  · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [if_neg]
    intro hab; exact ha (hab ▸ hb)
  · simp only [ha, hb, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, zero_add]
    rw [iso_entry h1]
    simp only [Fin.ext_iff]
    congr 1
    apply propext
    omega
theorem mul_cols_iso {ι : Type} [Fintype ι] {w w' : ℕ} (A : Matrix ι (Fin w) ℂ) (E : Matrix (Fin w) (Fin w) ℂ)
    (hA : IsIsometry A) (hE : IsIsometry E) (hw : w' ≤ w) :
    IsIsometry (A * Matrix.of fun (a : Fin w) (b : Fin w') => E a ⟨b.val, lt_of_lt_of_le b.isLt hw⟩) := by
  unfold IsIsometry at *
  have hB : (Matrix.of fun (a : Fin w) (b : Fin w') => E a ⟨b.val, lt_of_lt_of_le b.isLt hw⟩) =
      E.submatrix id (Fin.castLE hw) := rfl
  rw [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.conjTranspose, hA,
    Matrix.one_mul, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    hE, Matrix.submatrix_one _ (Fin.castLE_injective hw)]
def IsoFam {L J : ℕ} (x : Σ w : ℕ, Bits L → Matrix (Bits J) (Fin w) ℂ) : Prop :=
  ∀ s, IsIsometry (x.2 s)
theorem stages_iso (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) :
    ∀ j, IsoFam (alg4Stages ch n k M p δL rnd out j).val
  | 0 => by
    intro s
    show (Matrix.of fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ)).conjTranspose *
      (Matrix.of fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ)) = 1
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [Matrix.mul_apply]
  | j + 1 => by
    have ih := stages_iso ch n k M p δL rnd out j
    have hM : ∀ s' : Bits (n - (j + 1)), IsIsometry (mergeU (J := j + 1) (J' := j)
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s' 0))
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s' 1))) :=
      fun s' => mergeU_iso _ _ (ih _) (ih _)
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      intro s
      simp only [tbind_val, tpure_val]
      have hE := (ch.spec _ _ (alg3Decode_herm ch n (n - (j + 1)) (j + 1)
        (2 * (alg4Stages ch n k M p δL rnd out j).val.fst) k M
        (p / 2 ^ (n - (j + 1))) δL (alg4Rounds n k M p j)
        (fun s => mergeU (J := j + 1) (J' := j)
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s 0))
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s 1)))
        (rnd ⟨j, h.1⟩) (fun r x jj => out ⟨⟨j, h.1⟩, (r, x, jj)⟩) s)).1
      have := mul_cols_iso _ _ (hM s) hE (min_le_right k _)
      rw [← matMulC_val] at this
      exact this
    · rw [dif_neg h]
      intro s
      exact hM s
theorem stages_pos (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) :
    ∀ j, 1 ≤ (alg4Stages ch n k M p δL rnd out j).val.1
  | 0 => le_refl _
  | j + 1 => by
    have ih := stages_pos ch n k M p δL rnd out hk j
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      simp only [tbind_val, tpure_val]
      exact le_min hk (by omega)
    · rw [dif_neg h]
      simp only [tpure_val]
      omega
end QuantumOnePCA369.PauliPCA.DETaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.DETaux
open SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma trace_proj_le {N P : Matrix ι ι ℂ} (hN : N.PosSemidef) (hPP : P * P = P) (hPH : Pᴴ = P) :
    (N * P).trace.re ≤ N.trace.re := by
  have h0 := trace_re_nonneg_of_psd (hN.conjTranspose_mul_mul_same (1 - P))
  have hQ : (1 - P) * (1 - P) = 1 - P := IsIdempotentElem.one_sub hPP
  have heq : ((1 - P)ᴴ * N * (1 - P)).trace = N.trace - (N * P).trace := by
    rw [trace_mul_cycle, conjTranspose_sub, conjTranspose_one, hPH, hQ, sub_mul, one_mul,
      trace_sub, trace_mul_comm P N]
  rw [heq, Complex.sub_re] at h0
  linarith
lemma trace_iso_le {κ : Type} [Fintype κ] [DecidableEq κ] {N : Matrix ι ι ℂ} (hN : N.PosSemidef)
    (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) : (Uᴴ * N * U).trace.re ≤ N.trace.re := by
  have e : (Uᴴ * N * U).trace = (N * (U * Uᴴ)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact trace_proj_le hN (iso_proj U hU).1 (iso_proj U hU).2
section rho
variable {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam Δ : ℝ)
noncomputable def nuOf : Matrix (Bits n) (Bits n) ℂ := ρ - (lam : ℂ) • vecMulVec ψ (star ψ)
lemma nu_psi (hψ : normSq2 ψ = 1) (heig : ρ *ᵥ ψ = (lam : ℂ) • ψ) : nuOf ρ ψ lam *ᵥ ψ = 0 := by
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [ip_self, hψ]; simp
  rw [nuOf, sub_mulVec, smul_mulVec, vmv_mulVec, hψψ, one_smul, heig, sub_self]
lemma nu_herm (hρ : IsDensity ρ) : (nuOf ρ ψ lam).IsHermitian := by
  have h1 : (vecMulVec ψ (star ψ))ᴴ = vecMulVec ψ (star ψ) := by
    ext i j; simp [vecMulVec, mul_comm]
  unfold IsHermitian nuOf
  rw [conjTranspose_sub, conjTranspose_smul, h1, hρ.1.isHermitian.eq]; simp
lemma nu_quad (hρ : IsDensity ρ) (hψ : normSq2 ψ = 1) (heig : ρ *ᵥ ψ = (lam : ℂ) • ψ) (x : Bits n → ℂ) :
    star x ⬝ᵥ (nuOf ρ ψ lam *ᵥ x) =
      star (x - (star ψ ⬝ᵥ x) • ψ) ⬝ᵥ (ρ *ᵥ (x - (star ψ ⬝ᵥ x) • ψ)) := by
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [ip_self, hψ]; simp
  have hνψ := nu_psi ρ ψ lam hψ heig
  have hH := (nu_herm ρ ψ lam hρ).eq
  set w := x - (star ψ ⬝ᵥ x) • ψ with hw
  have h1 : nuOf ρ ψ lam *ᵥ x = nuOf ρ ψ lam *ᵥ w := by
    rw [hw, mulVec_sub, mulVec_smul, hνψ, smul_zero, sub_zero]
  have h2 : star x ⬝ᵥ (nuOf ρ ψ lam *ᵥ w) = star w ⬝ᵥ (nuOf ρ ψ lam *ᵥ w) := by
    rw [ip_herm hH, h1, ← ip_herm hH]
  have hwψ : star ψ ⬝ᵥ w = 0 := off_orth ψ x hψψ
  have h3 : star w ⬝ᵥ (nuOf ρ ψ lam *ᵥ w) = star w ⬝ᵥ (ρ *ᵥ w) := by
    rw [nuOf, sub_mulVec, smul_mulVec, vmv_mulVec, hwψ, zero_smul, smul_zero, sub_zero]
  rw [h1, h2, h3]
lemma nu_psd (hρ : IsDensity ρ) (hψ : normSq2 ψ = 1) (heig : ρ *ᵥ ψ = (lam : ℂ) • ψ) :
    (nuOf ρ ψ lam).PosSemidef := by
  refine psd_of_re (nu_herm ρ ψ lam hρ) (fun x => ?_)
  rw [nu_quad ρ ψ lam hρ hψ heig]
  exact (Complex.nonneg_iff.mp (hρ.1.dotProduct_mulVec_nonneg _)).1
lemma nu_bd (hρ : IsDensity ρ) (hψ : normSq2 ψ = 1) (heig : ρ *ᵥ ψ = (lam : ℂ) • ψ)
    (hgap : ∀ w : Bits n → ℂ, braket ψ w = 0 → (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w)
    (hΔl : Δ ≤ lam) (x : Bits n → ℂ) :
    (star x ⬝ᵥ (nuOf ρ ψ lam *ᵥ x)).re ≤ (lam - Δ) * normSq2 x := by
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [ip_self, hψ]; simp
  rw [nu_quad ρ ψ lam hρ hψ heig]
  have h1 := hgap _ (off_orth ψ x hψψ)
  simp only [braket_eq] at h1
  rw [off_norm ψ x hψψ] at h1
  have := Complex.normSq_nonneg (star ψ ⬝ᵥ x)
  nlinarith
lemma nu_trace (hρ : IsDensity ρ) (hψ : normSq2 ψ = 1) : (nuOf ρ ψ lam).trace.re = 1 - lam := by
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [ip_self, hψ]; simp
  rw [nuOf, trace_sub, trace_smul, trace_vecMulVec, dotProduct_comm, hψψ, hρ.2]; simp
lemma exists_orth {n : ℕ} (hn : 1 ≤ n) (ψ : Bits n → ℂ) :
    ∃ w : Bits n → ℂ, braket ψ w = 0 ∧ normSq2 w ≠ 0 := by
  set a : Bits n := fun _ => 0
  set a' : Bits n := fun i => if i.val = 0 then 1 else 0
  have haa : a ≠ a' := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [a, a'] at this
  by_cases h0 : ψ a = 0 ∧ ψ a' = 0
  · refine ⟨Pi.single a 1, ?_, ?_⟩
    · simp [braket, Pi.single_apply, h0.1]
    · simp [normSq2, Pi.single_apply]
  · refine ⟨fun x => if x = a then star (ψ a') else if x = a' then -star (ψ a) else 0, ?_, ?_⟩
    · unfold braket
      rw [Fintype.sum_eq_add a a' haa]
      · simp [haa.symm, mul_comm]
      · intro x hx
        simp [hx.1, hx.2]
    · intro hz
      apply h0
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ Complex.normSq
          ((fun x => if x = a then star (ψ a') else if x = a' then -star (ψ a) else 0) k) :=
        fun k _ => Complex.normSq_nonneg _
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a' (Finset.mem_univ _)
      simp [haa.symm] at h1 h2
      exact ⟨h2, h1⟩
lemma lam_ge (hn : 1 ≤ n) (hρ : IsDensity ρ)
    (hgap : ∀ w : Bits n → ℂ, braket ψ w = 0 → (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) :
    Δ ≤ lam := by
  obtain ⟨w, hw, hw0⟩ := exists_orth hn ψ
  have hpos : 0 < normSq2 w := lt_of_le_of_ne (normSq2_nonneg w) (Ne.symm hw0)
  have h1 := hgap w hw
  have h2 : 0 ≤ (braket w (ρ.mulVec w)).re :=
    (Complex.nonneg_iff.mp (hρ.1.dotProduct_mulVec_nonneg w)).1
  nlinarith
lemma lam_le_one (hρ : IsDensity ρ) (hψ : normSq2 ψ = 1) (heig : ρ *ᵥ ψ = (lam : ℂ) • ψ) :
    lam ≤ 1 := by
  have hν := nu_psd ρ ψ lam hρ hψ heig
  have := trace_re_nonneg_of_psd hν
  rw [nu_trace ρ ψ lam hρ hψ] at this
  linarith
end rho
section pfx
variable {n : ℕ}
lemma pb_add (ℓ m : ℕ) (A B : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ) :
    prefixBlock ℓ m (A + B) s = prefixBlock ℓ m A s + prefixBlock ℓ m B s := rfl
lemma pb_rank1 (ℓ m : ℕ) (c : ℂ) (ψ : Bits n → ℂ) (s : Bits ℓ) :
    prefixBlock ℓ m (c • vecMulVec ψ (star ψ)) s =
      c • vecMulVec (psub ψ s : Bits m → ℂ) (star (psub ψ s : Bits m → ℂ)) := by
  ext y y'; simp [prefixBlock, vecMulVec, psub]
lemma pb_rho (ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam : ℝ) (s : Bits ℓ) :
    prefixBlock ℓ m ρ s = (lam : ℂ) • vecMulVec (psub ψ s : Bits m → ℂ) (star (psub ψ s : Bits m → ℂ))
      + prefixBlock ℓ m (nuOf ρ ψ lam) s := by
  rw [← pb_rank1, ← pb_add]; unfold nuOf; congr 1; abel
lemma pb_psd (ℓ m : ℕ) {N : Matrix (Bits n) (Bits n) ℂ} (hN : N.PosSemidef) (s : Bits ℓ) :
    (prefixBlock ℓ m N s).PosSemidef :=
  hN.submatrix (fun y : Bits m => joinBits n s y)
lemma pb_herm (ℓ m : ℕ) {N : Matrix (Bits n) (Bits n) ℂ} (hN : N.IsHermitian) (s : Bits ℓ) :
    (prefixBlock ℓ m N s).IsHermitian :=
  hN.submatrix (fun y : Bits m => joinBits n s y)
lemma pb_mass (ℓ m : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam : ℝ) (s : Bits ℓ) :
    prefixMass ℓ m ρ s = lam * normSq2 (psub ψ s : Bits m → ℂ) +
      (prefixBlock ℓ m (nuOf ρ ψ lam) s).trace.re := by
  unfold prefixMass
  rw [pb_rho ℓ m ρ ψ lam s, trace_add, trace_smul, trace_vecMulVec, dotProduct_comm, ip_self,
    Complex.add_re]
  simp
lemma pb_trace_sum (ℓ m : ℕ) (h : ℓ + m = n) (N : Matrix (Bits n) (Bits n) ℂ) :
    ∑ s : Bits ℓ, (prefixBlock ℓ m N s).trace.re = N.trace.re := by
  rw [trace, Complex.re_sum, sum_join h]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [trace, Complex.re_sum]; rfl
end pfx
end QuantumOnePCA369.PauliPCA.DETaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.SPECaux
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma pruning_linear (v : ι → ℂ) (lam t : ℝ) (ν ξ P : Matrix ι ι ℂ) (k : ℕ)
    (hlam : 0 < lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (hk : 1 ≤ k)
    (hP : IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν + ξ) P k) (ht : ν.trace.re ≤ t) :
    normSq2 ((1 - P) *ᵥ v) ≤ t / (lam * k) + 2 * ‖ξ‖ / lam := by
  set S := (lam : ℂ) • vecMulVec v (star v) + ν + ξ with hS
  have hP' := hP
  obtain ⟨⟨hPP, hPH⟩, -, hcomm, -⟩ := hP'
  set Q := 1 - P with hQ
  have hQQ : Q * Q = Q := IsIdempotentElem.one_sub hPP
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  set w := Q *ᵥ v with hw
  have hPw : P *ᵥ w = 0 := by
    rw [hw, mulVec_mulVec, hQ, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  set x := normSq2 w with hx
  set T0 := ν.trace.re with hT0
  set g := ‖ξ‖ with hg
  have hvw : star v ⬝ᵥ w = (x : ℂ) := by rw [hw, proj_norm hQQ hQH]
  have hwv : star w ⬝ᵥ v = (x : ℂ) := by
    rw [← star_ip, hvw]; simp
  have hF := topk_ker hS hν hξ hk hP w hPw
  have hSw : star w ⬝ᵥ (S *ᵥ w) = (lam : ℂ) * ((x : ℂ) * (x : ℂ)) + star w ⬝ᵥ (ν *ᵥ w)
      + star w ⬝ᵥ (ξ *ᵥ w) := by
    rw [hS, add_mulVec, add_mulVec, smul_mulVec, vmv_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvw, hwv]
  set a := (star w ⬝ᵥ (ν *ᵥ w)).re with ha
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hν.dotProduct_mulVec_nonneg w)).1
  have hx0 : 0 ≤ x := normSq2_nonneg w
  have hT00 : 0 ≤ T0 := trace_re_nonneg_of_psd hν
  have hg0 : 0 ≤ g := norm_nonneg _
  have H1 : lam * x ^ 2 + a ≤ (T0 / k + 2 * g) * x := by
    have e := congrArg Complex.re hSw
    simp only [Complex.add_re] at e
    have e2 : ((lam : ℂ) * ((x : ℂ) * (x : ℂ))).re = lam * x ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [e2] at e
    have hξw := re_ip_mulVec_le ξ w
    have := neg_abs_le (star w ⬝ᵥ (ξ *ᵥ w)).re
    nlinarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hTk : T0 / k ≤ t / k := div_le_div_of_nonneg_right ht hkpos.le
  have hTk0 : 0 ≤ T0 / k := div_nonneg hT00 hkpos.le
  have hlx : lam * x ≤ t / k + 2 * g := by
    rcases hx0.lt_or_eq with hxp | hxz
    · have : lam * x * x ≤ (T0 / k + 2 * g) * x := by nlinarith
      have := le_of_mul_le_mul_right this hxp
      linarith
    · rw [← hxz, mul_zero]; linarith
  have e : t / (lam * k) + 2 * g / lam = (t / k + 2 * g) / lam := by
    field_simp
  rw [e, le_div_iff₀ hlam]
  linarith
end QuantumOnePCA369.PauliPCA.SPECaux
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix
set_option linter.unusedSectionVars false
namespace QuantumOnePCA369.PauliPCA.LEaux
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.SPECaux QuantumOnePCA369.PauliPCA.DETaux
lemma compress_rank1 {α κ : Type} [Fintype α] [Fintype κ] (U : Matrix α κ ℂ) (a : α → ℂ) :
    Uᴴ * vecMulVec a (star a) * U = vecMulVec (Uᴴ *ᵥ a) (star (Uᴴ *ᵥ a)) := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring
theorem layer_exact_loss {n ℓ m w k : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ)
    (lam : ℝ) (Ut : Bits ℓ → Matrix (Bits m) (Fin w) ℂ) (P : Bits ℓ → Matrix (Fin w) (Fin w) ℂ)
    (hn : ℓ + m = n) (hρ : IsDensity ρ) (hψ : normSq2 ψ = 1) (heig : ρ *ᵥ ψ = (lam : ℂ) • ψ)
    (hlam : 0 < lam) (hk : 1 ≤ k) (hU : ∀ s, (Ut s)ᴴ * Ut s = 1)
    (hP : ∀ s, IsTopKProj ((Ut s)ᴴ * prefixBlock ℓ m ρ s * Ut s) (P s) k) :
    ∑ s, normSq2 ((1 - P s) *ᵥ ((Ut s)ᴴ *ᵥ (fun y : Bits m => ψ (joinBits n s y)))) ≤
      (1 - lam) / (lam * k) := by
  have hν := nu_psd ρ ψ lam hρ hψ heig
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlk : 0 < lam * k := mul_pos hlam hk0
  have key : ∀ s, normSq2 ((1 - P s) *ᵥ ((Ut s)ᴴ *ᵥ (fun y : Bits m => ψ (joinBits n s y)))) ≤
      (prefixBlock ℓ m (nuOf ρ ψ lam) s).trace.re / (lam * k) := by
    intro s
    set v := (Ut s)ᴴ *ᵥ (fun y : Bits m => ψ (joinBits n s y)) with hv
    set N := (Ut s)ᴴ * prefixBlock ℓ m (nuOf ρ ψ lam) s * Ut s with hN
    have hNpsd : N.PosSemidef := (pb_psd ℓ m hν s).conjTranspose_mul_mul_same (Ut s)
    have heq : (Ut s)ᴴ * prefixBlock ℓ m ρ s * Ut s = (lam : ℂ) • vecMulVec v (star v) + N + 0 := by
      rw [add_zero, pb_rho ℓ m ρ ψ lam s, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, hN, hv]
      congr 2
      exact compress_rank1 (Ut s) _
    have hPs := hP s
    rw [heq] at hPs
    have h1 := pruning_linear v lam N.trace.re N 0 (P s) k hlam hNpsd (by simp [IsHermitian]) hk hPs le_rfl
    rw [norm_zero, mul_zero, zero_div, add_zero] at h1
    have h2 : N.trace.re ≤ (prefixBlock ℓ m (nuOf ρ ψ lam) s).trace.re :=
      trace_iso_le (pb_psd ℓ m hν s) (Ut s) (hU s)
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hlk.le)
  calc ∑ s, normSq2 ((1 - P s) *ᵥ ((Ut s)ᴴ *ᵥ (fun y : Bits m => ψ (joinBits n s y))))
      ≤ ∑ s : Bits ℓ, (prefixBlock ℓ m (nuOf ρ ψ lam) s).trace.re / (lam * k) :=
        Finset.sum_le_sum fun s _ => key s
    _ = (nuOf ρ ψ lam).trace.re / (lam * k) := by
        rw [← Finset.sum_div, pb_trace_sum ℓ m hn]
    _ = (1 - lam) / (lam * k) := by rw [nu_trace ρ ψ lam hρ hψ]
end QuantumOnePCA369.PauliPCA.LEaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {n ℓ m w k : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam : ℝ)
      (Ut : Bits ℓ → Matrix (Bits m) (Fin w) ℂ) (Pj : Bits ℓ → Matrix (Fin w) (Fin w) ℂ),
      ℓ + m = n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < lam → 1 ≤ k →
      (∀ s, IsIsometry (Ut s)) →
      (∀ s, IsTopKProj ((Ut s).conjTranspose * prefixBlock ℓ m ρ s * Ut s) (Pj s) k) →
      ∑ s, normSq2 ((1 - Pj s).mulVec
          ((Ut s).conjTranspose.mulVec (fun y : Bits m => ψ (joinBits n s y)))) ≤
        (1 - lam) / (lam * k) := by
  intro n ℓ m w k ρ ψ lam Ut Pj hn hρ hψ heig hlam hk hU hP
  exact QuantumOnePCA369.PauliPCA.LEaux.layer_exact_loss ρ ψ lam Ut Pj hn hρ hψ heig hlam hk hU hP
