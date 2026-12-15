-- Prove2me | solution 1 for EisertEntQIT.ModifiedREE.proposition_2_7
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:15:28.129005+00:00
-- url     : https://prove2.me/submissions/68b86f28-5ad5-4650-9c40-17b1946f6946

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures

open EisertEntQIT.ModifiedREE WildeQIT WildeQIT.QMemory Matrix
open scoped ComplexOrder Kronecker

namespace M433

abbrev Ix := Fin 2 × Fin 2

noncomputable def e10 : Ix → ℂ := Pi.single (1,0) 1
def w1 (v : Fin 2 → ℂ) : Ix → ℂ := fun x => if x.2 = 1 then v x.1 else 0

lemma state_key (α β : Matrix (Fin 2) (Fin 2) ℂ) (hα : EisertEntQIT.Negativity.IsState α)
    (hβ : EisertEntQIT.Negativity.IsState β) (v : Fin 2 → ℂ) (hv0 : v 0 ≠ 0)
    (h1 : α 1 1 * β 0 0 = 0) (h2 : (star v ⬝ᵥ (α *ᵥ v)) * β 1 1 = 0) : β 0 1 = 0 := by
  rcases mul_eq_zero.1 h1 with ha | hb
  · rcases mul_eq_zero.1 h2 with hq | hb'
    · exfalso
      have e1 : α *ᵥ Pi.single 1 1 = 0 := by
        rw [← hα.1.dotProduct_mulVec_zero_iff]
        simpa [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply] using ha
      have ev : α *ᵥ v = 0 := (hα.1.dotProduct_mulVec_zero_iff v).1 hq
      have a01 : α 0 1 = 0 := by
        have := congrFun e1 0; simpa [mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using this
      have a00 : α 0 0 = 0 := by
        have := congrFun ev 0
        simp [mulVec, dotProduct, Fin.sum_univ_two, a01] at this
        tauto
      have := hα.2
      simp [trace, Fin.sum_univ_two, a00, ha] at this
    · have e1 : β *ᵥ Pi.single 1 1 = 0 := by
        rw [← hβ.1.dotProduct_mulVec_zero_iff]
        simpa [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply] using hb'
      have := congrFun e1 0; simpa [mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using this
  · have e0 : β *ᵥ Pi.single 0 1 = 0 := by
      rw [← hβ.1.dotProduct_mulVec_zero_iff]
      simpa [dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply] using hb
    have h10 : β 1 0 = 0 := by
      have := congrFun e0 1; simpa [mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using this
    have hh := congrFun (congrFun hβ.1.1 0) 1
    simp [conjTranspose_apply] at hh
    rw [← hh, h10]; simp


lemma kron_e10 (α β : Matrix (Fin 2) (Fin 2) ℂ) : ((α ⊗ₖ β) *ᵥ e10) (1, 0) = α 1 1 * β 0 0 := by
  simp [e10, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply,
    kroneckerMap_apply]

lemma kron_w1 (α β : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    star (w1 v) ⬝ᵥ ((α ⊗ₖ β) *ᵥ w1 v) = (star v ⬝ᵥ (α *ᵥ v)) * β 1 1 := by
  simp [w1, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply]
  ring

lemma sep_off (ρ : Matrix Ix Ix ℂ) (hs : EisertEntQIT.Negativity.IsSeparable ρ)
    (v : Fin 2 → ℂ) (hv0 : v 0 ≠ 0) (h0 : ρ *ᵥ e10 = 0) (h1 : ρ *ᵥ w1 v = 0) :
    trA ρ 0 1 = 0 := by
  obtain ⟨k, p, ρA, ρB, hp, hsum, hA, hB, rfl⟩ := hs
  have E0 : ∑ i, (p i : ℂ) * (ρA i 1 1 * ρB i 0 0) = 0 := by
    have := congrFun h0 (1, 0)
    rw [Matrix.sum_mulVec] at this
    simpa [Finset.sum_apply, smul_mulVec, kron_e10] using this
  have E1 : ∑ i, (p i : ℂ) * ((star v ⬝ᵥ (ρA i *ᵥ v)) * ρB i 1 1) = 0 := by
    have := congrArg (fun z => star (w1 v) ⬝ᵥ z) h1
    simp only [Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, kron_w1,
      dotProduct_zero] at this
    simpa using this
  have n0 : ∀ i ∈ Finset.univ, 0 ≤ (p i : ℂ) * (ρA i 1 1 * ρB i 0 0) := fun i _ =>
    mul_nonneg (by exact_mod_cast hp i) (mul_nonneg ((hA i).1.diag_nonneg) ((hB i).1.diag_nonneg))
  have n1 : ∀ i ∈ Finset.univ, 0 ≤ (p i : ℂ) * ((star v ⬝ᵥ (ρA i *ᵥ v)) * ρB i 1 1) := fun i _ =>
    mul_nonneg (by exact_mod_cast hp i)
      (mul_nonneg ((hA i).1.dotProduct_mulVec_nonneg v) ((hB i).1.diag_nonneg))
  have Z0 := (Finset.sum_eq_zero_iff_of_nonneg n0).1 E0
  have Z1 := (Finset.sum_eq_zero_iff_of_nonneg n1).1 E1
  have key : ∀ i, (p i : ℂ) * ρB i 0 1 = 0 := by
    intro i
    by_cases hpi : (p i : ℂ) = 0
    · simp [hpi]
    · have a := (mul_eq_zero.1 (Z0 i (Finset.mem_univ _))).resolve_left hpi
      have b := (mul_eq_zero.1 (Z1 i (Finset.mem_univ _))).resolve_left hpi
      rw [state_key (ρA i) (ρB i) (hA i) (hB i) v hv0 a b, mul_zero]
  have tr1 : ∀ i, ρA i 0 0 + ρA i 1 1 = 1 := fun i => by
    have := (hA i).2; simpa [trace, Fin.sum_univ_two] using this
  simp only [trA, Matrix.of_apply, Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply,
    kroneckerMap_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := key i
  calc _ = (p i : ℂ) * ρB i 0 1 * (ρA i 0 0 + ρA i 1 1) := by ring
    _ = 0 := by rw [this, zero_mul]

lemma top_of (P : Matrix Ix Ix ℂ) (v : Fin 2 → ℂ) (hv0 : v 0 ≠ 0) (hw0 : P *ᵥ e10 = 0)
    (hw1 : P *ᵥ w1 v = 0) (hoff : trA P 0 1 ≠ 0) : muRelEnt 1 P = ⊤ := by
  refine le_antisymm le_top ?_
  refine le_iInf₂ fun ω hω => le_iInf₂ fun ρ hρ => ?_
  have hX : ((1:ℝ):ℂ) • P + ((1 - 1 : ℝ) : ℂ) • ω = P := by simp
  rw [hX]
  unfold qRelEntropy
  split_ifs with hk
  · exfalso
    have k0 : ρ *ᵥ e10 = 0 := by
      have := hk (x := e10) (by simpa [Matrix.toLin'_apply] using hw0)
      simpa [Matrix.toLin'_apply] using this
    have k1 : ρ *ᵥ w1 v = 0 := by
      have := hk (x := w1 v) (by simpa [Matrix.toLin'_apply] using hw1)
      simpa [Matrix.toLin'_apply] using this
    apply hoff
    rw [← hρ.2.1]
    exact sep_off ρ hρ.1 v hv0 k0 k1
  · exact le_rfl

noncomputable def e00 : Ix → ℂ := Pi.single (0,0) 1
noncomputable def e11 : Ix → ℂ := Pi.single (1,1) 1

noncomputable def sig : Matrix Ix Ix ℂ :=
  (1/4 : ℂ) • (vecMulVec (e00 + e11) (star (e00 + e11)) + vecMulVec e00 (star e00) +
    vecMulVec e11 (star e11))

lemma sig_apply (x y : Ix) : sig x y =
    (if x = (0,0) ∧ y = (0,0) then 1/2 else if x = (1,1) ∧ y = (1,1) then 1/2
     else if x = (0,0) ∧ y = (1,1) then 1/4 else if x = (1,1) ∧ y = (0,0) then 1/4 else 0) := by
  obtain ⟨i, j⟩ := x; obtain ⟨k, l⟩ := y
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [sig, e00, e11, vecMulVec_apply] <;> norm_num

lemma sig_density : IsDensityOperator sig := by
  refine ⟨?_, ?_⟩
  · unfold sig
    refine PosSemidef.smul ?_ (by positivity)
    exact ((posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)).add
      (posSemidef_vecMulVec_self_star _)
  · simp [trace, sig_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num

noncomputable def cc : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/4; 1/4, 1/2]

lemma branch_eq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    branch (fun _ : Unit => liftA (b := Fin 2) A) sig =
      Matrix.of fun x y => cc x.2 y.2 * A x.1 x.2 * star (A y.1 y.2) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases j <;> fin_cases l <;>
    simp [branch, liftA, mul_apply, sig_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      kroneckerMap_apply, conjTranspose_apply, cc] <;> ring_nf <;> simp

lemma prob_pos (A : Matrix (Fin 2) (Fin 2) ℂ) (h11 : A 1 1 ≠ 0) :
    0 < branchProb (fun _ : Unit => liftA (b := Fin 2) A) sig := by
  unfold branchProb
  rw [branch_eq]
  simp only [trace, diag, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, cc]
  simp only [Complex.add_re, Complex.mul_re]
  have hs : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
    rw [Complex.star_def, Complex.mul_conj]; simp
  have hs' : ∀ z : ℂ, (z * star z).im = 0 := fun z => by
    rw [Complex.star_def, Complex.mul_conj]; simp
  have := Complex.normSq_pos.2 h11
  simp [mul_assoc, hs, hs']
  rw [Complex.normSq_apply] at this
  nlinarith [mul_self_nonneg (A 0 0).re, mul_self_nonneg (A 0 0).im, mul_self_nonneg (A 0 1).re,
    mul_self_nonneg (A 0 1).im, mul_self_nonneg (A 1 0).re, mul_self_nonneg (A 1 0).im]

lemma post_top (A : Matrix (Fin 2) (Fin 2) ℂ) (h10 : A 1 0 = 0) (h11 : A 1 1 ≠ 0)
    (hs : ∑ i, A i 0 * star (A i 1) ≠ 0) :
    muRelEnt 1 (postState (fun _ : Unit => liftA (b := Fin 2) A) sig) = ⊤ := by
  have hp := prob_pos A h11
  set p := branchProb (fun _ : Unit => liftA (b := Fin 2) A) sig
  have hp' : ((p : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hp.ne')
  refine top_of _ ![star (A 1 1), -star (A 0 1)] (by simpa using h11) ?_ ?_ ?_
  · unfold postState; rw [smul_mulVec, branch_eq]
    ext ⟨i, j⟩
    simp [e10, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply, h10]
  · unfold postState; rw [smul_mulVec, branch_eq]
    ext ⟨i, j⟩
    simp [w1, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    right; ring
  · unfold postState; rw [branch_eq]
    simp only [trA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    refine mul_ne_zero hp' ?_
    simp only [cc, Fin.sum_univ_two] at hs ⊢
    simp
    simp only [Complex.star_def] at hs
    intro h; apply hs; linear_combination 4 * h

noncomputable def pA : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![diagonal ![1, 0], diagonal ![0, 1]]
noncomputable def rho0 : Matrix Ix Ix ℂ :=
  ∑ i, (((![1/2, 1/2] : Fin 2 → ℝ) i : ℝ) : ℂ) • (pA i ⊗ₖ pA i)

lemma pA_state (i : Fin 2) : EisertEntQIT.Negativity.IsState (pA i) := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;>
    simp [pA, trace, Fin.sum_univ_two, posSemidef_diagonal_iff, Fin.forall_fin_two]

lemma rho0_mem : rho0 ∈ locSep sig := by
  refine ⟨⟨2, ![1/2, 1/2], pA, pA, ?_, ?_, pA_state, pA_state, rfl⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · ext j l
    fin_cases j <;> fin_cases l <;>
      simp [trA, rho0, pA, sig_apply, Fin.sum_univ_two, Matrix.sum_apply, kroneckerMap_apply] <;>
      norm_num
  · ext j l
    fin_cases j <;> fin_cases l <;>
      simp [trB, rho0, pA, sig_apply, Fin.sum_univ_two, Matrix.sum_apply, kroneckerMap_apply] <;>
      norm_num

lemma sig_fin : muRelEnt 1 sig ≠ ⊤ := by
  have h1 : muRelEnt 1 sig ≤ qRelEntropy rho0 (((1:ℝ):ℂ) • sig + ((1 - 1 : ℝ) : ℂ) • rho0) :=
    (biInf_le _ rho0_mem).trans (biInf_le _ rho0_mem)
  have hX : ((1:ℝ):ℂ) • sig + ((1 - 1 : ℝ) : ℂ) • rho0 = sig := by simp
  rw [hX] at h1
  refine ne_top_of_le_ne_top ?_ h1
  unfold qRelEntropy
  rw [if_pos]
  · exact EReal.coe_ne_top _
  · intro x hx
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    have a := congrFun hx (0, 0)
    have b := congrFun hx (1, 1)
    simp [mulVec, dotProduct, sig_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at a b
    have x0 : x (0, 0) = 0 := by linear_combination (8/3 : ℂ) * a - (4/3 : ℂ) * b
    have x1 : x (1, 1) = 0 := by linear_combination (8/3 : ℂ) * b - (4/3 : ℂ) * a
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [mulVec, dotProduct, rho0, pA, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.sum_apply, kroneckerMap_apply, x0, x1]

noncomputable def A0 : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 12/25; 0, 12/25]
noncomputable def A1 : Matrix (Fin 2) (Fin 2) ℂ := !![4/5, -9/25; 0, 16/25]
noncomputable def Aop : Fin 2 → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun i _ => ![A0, A1] i

lemma Aop_complete : ∑ i, ∑ j, (Aop i j)ᴴ * Aop i j = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Aop, A0, A1, Fin.sum_univ_two, mul_apply, conjTranspose_apply, map_ofNat] <;> norm_num

end M433

open M433

theorem solution : ¬ (∀ {N : ℕ} (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1),
    IsEntanglementMonotone (muRelEnt (a := Fin N) (b := Fin N) μ) ∧
      (μ < 1 → ∀ σ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, WildeQIT.IsDensityOperator σ →
        muRelEnt μ σ ≠ ⊤)) := by
  intro h
  have hm := (h (N := 2) 1 zero_le_one le_rfl).1
  have h4 := hm.2.2.2.1 (Fin 2) Unit Aop sig sig_density Aop_complete
  rw [Fin.sum_univ_two] at h4
  have t0 : muRelEnt 1 (postState (fun j => liftA (b := Fin 2) (Aop 0 j)) sig) = ⊤ := by
    have := post_top A0 (by simp [A0]) (by simp [A0])
      (by simp [A0, Fin.sum_univ_two])
    simpa [Aop] using this
  have t1 : muRelEnt 1 (postState (fun j => liftA (b := Fin 2) (Aop 1 j)) sig) = ⊤ := by
    have := post_top A1 (by simp [A1]) (by simp [A1])
      (by simp [A1, Fin.sum_univ_two])
    simpa [Aop] using this
  have p0 : 0 < branchProb (fun j => liftA (b := Fin 2) (Aop 0 j)) sig := by
    have := prob_pos A0 (by simp [A0]); simpa [Aop] using this
  have p1 : 0 < branchProb (fun j => liftA (b := Fin 2) (Aop 1 j)) sig := by
    have := prob_pos A1 (by simp [A1]); simpa [Aop] using this
  rw [t0, t1, EReal.coe_mul_top_of_pos p0, EReal.coe_mul_top_of_pos p1, EReal.top_add_top,
    top_le_iff] at h4
  exact sig_fin h4
