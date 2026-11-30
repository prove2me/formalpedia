-- Prove2me | solution 1 for RennerKoenig.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:14:29.273415+00:00
-- url     : https://prove2.me/submissions/19ff649e-ad6b-4053-abc0-8b4f74c0c96f

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_88.hex_86.Def_RennerKoenig_chosenBasis
import Definitions.hex_66.hex_44.Def_RennerKoenig_avg
import Definitions.hex_c2.hex_01.Def_RennerKoenig_cond
import Definitions.hex_0e.hex_2b.Def_RennerKoenig_prob
import Definitions.hex_cc.hex_67.Def_RennerKoenig_withReg

open RennerKoenig QAlgorithms.Papers.Independent.Dependency50.P13
open scoped InnerProductSpace

open ContinuousLinearMap
open scoped ComplexOrder ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem parseval_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have hh := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert hh using 1
  · ext i
    change _ = (inner ℂ x (b i) * inner ℂ (b i) x).re
    rw [mul_comm, ← inner_conj_symm x (b i), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [inner_self_eq_norm_sq_to_K]
    change ‖x‖^2 = ((Complex.ofReal ‖x‖)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem density_norm {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : ScutaruFid.IsDensityOperator b T) : ‖T‖ ≤ 1 := by
  obtain ⟨_,⟨hstar,hpos⟩,htrace⟩ := ht
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from hstar)
  have ht0 : 0 ≤ T := (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := hpos x; rw [← adjoint_inner_left T x x,hstar] at hh; exact hh⟩))
  let S := CFC.sqrt T
  have hs : S.adjoint = S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hs2 : S*S = T := CFC.sqrt_mul_sqrt_self T ht0
  have diag (x : H) : inner ℂ x (T x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left, hs, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  change (∑' i, inner ℂ (b i) (T (b i))) = 1 at htrace
  have summ : Summable (fun i => inner ℂ (b i) (T (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have mass : HasSum (fun i => ‖S (b i)‖^2) 1 := by
    simpa only [Complex.reCLM_apply,diag,Complex.ofReal_re,Complex.one_re] using (summ.hasSum_iff.2 htrace).mapL Complex.reCLM
  have bound : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hsq := (parseval_sq b (S x)).summable.tsum_le_tsum
      (g := fun i => ‖S (b i)‖^2*‖x‖^2) (fun i => by
        rw [← adjoint_inner_left, hs, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2) (mass.summable.mul_right _)
    simpa [(parseval_sq b (S x)).tsum_eq, tsum_mul_right, mass.tsum_eq] using hsq
  rw [← hs2]; exact (norm_mul_le _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr bound) (norm_nonneg S)])

private noncomputable def place {α : Type*} (x : α) :
    (H →L[ℂ] H) →L[ℂ] (Reg α H →L[ℂ] Reg α H) := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 x
  exact ((compL ℂ (Reg α H) H (Reg α H)) J).comp ((compL ℂ (Reg α H) H H).flip J.adjoint)

private theorem place_apply {α : Type*} (x : α) (T : H →L[ℂ] H) :
    place x T = block x T := rfl

private theorem block_norm {α : Type*} (x : α) (T : H →L[ℂ] H) : ‖block x T‖ ≤ ‖T‖ := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 x
  have hj : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun v => by
    simp [J,lp.singleContinuousLinearMap_apply,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)])
  change ‖J ∘L T ∘L J.adjoint‖ ≤ _
  calc
    _ ≤ ‖J‖ * (‖T‖ * ‖J.adjoint‖) := (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by rw [adjoint.norm_map]; gcongr
    _ = _ := by ring

private theorem weighted_sum {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ ≤ 1) : Summable (fun i => ((P i).toReal : ℂ) • F i) :=
  (ENNReal.summable_toReal P.tsum_coe_ne_top).of_norm_bounded (fun i => by
    rw [norm_smul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hF i))

private theorem weighted_cond {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H) (E : Set Ω) :
    ((prob P E : ℝ) : ℂ) • cond P F E = ∑' v : E, ((P v).toReal : ℂ) • F v := by
  classical
  rw [RennerKoenig.cond, smul_smul, ← tsum_subtype]
  by_cases h : prob P E = 0
  · have hsum := (ENNReal.summable_toReal P.tsum_coe_ne_top).subtype E
    have hz : ∑' v : E, (P v).toReal = 0 := by simpa [prob, ← tsum_subtype] using h
    have hv (i : E) : (P i).toReal = 0 := le_antisymm
      ((hsum.le_tsum i (fun _ _ => ENNReal.toReal_nonneg)).trans_eq hz) ENNReal.toReal_nonneg
    simp [h,hv]
  · simp [h]

theorem solution {Ω α : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : PMF Ω) (X : Ω → α) (ρ : Ω → H →L[ℂ] H)
    (hρ : ∀ ω, ScutaruFid.IsDensityOperator (chosenBasis H) (ρ ω)) :
    avg P (withReg X ρ) =
      ∑' x, ((prob P {ω | X ω = x} : ℝ) : ℂ) • block x (cond P ρ {ω | X ω = x}) := by
  classical
  have hn i := density_norm _ (hρ i)
  have h := (weighted_sum P (withReg X ρ) (fun i => (block_norm _ _).trans (hn i))).hasSum.tsum_fiberwise X
  rw [avg]
  refine h.tsum_eq.symm.trans (tsum_congr fun x => ?_)
  let E := X ⁻¹' {x}
  have eq (i : E) : X i = x := i.2
  change (∑' i : E, ((P i).toReal : ℂ) • block (X i) (ρ i)) = _
  simp_rw [eq]
  change _ = ((prob P E : ℝ) : ℂ) • place x (cond P ρ E)
  have hf : Summable (fun v : E => ((P v).toReal : ℂ) • ρ v) := (weighted_sum P ρ hn).subtype E
  rw [← map_smul,weighted_cond,(place x).map_tsum hf]
  apply tsum_congr; intro i
  exact ((place x).map_smul ((P i).toReal : ℂ) (ρ i)).symm
