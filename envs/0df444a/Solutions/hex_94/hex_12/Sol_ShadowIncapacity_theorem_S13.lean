-- Prove2me | solution 1 for ShadowIncapacity.theorem_S13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:01:01.886695+00:00
-- url     : https://prove2.me/submissions/a92d12ef-949d-44e1-95cf-3af6989cf4f9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit
import Theorems.hex_e6.hex_e6.Thm_ShadowIncapacity_lemma_S2
import Theorems.hex_8c.hex_83.Thm_ShadowIncapacity_theorem_S5
import Theorems.hex_38.hex_4a.Thm_ShadowIncapacity_proposition_S4
import Theorems.hex_d2.hex_d7.Thm_ShadowIncapacity_lemma_S11
import Theorems.hex_02.hex_95.Thm_ShadowIncapacity_proposition_S12
import Theorems.hex_25.hex_27.Thm_ShadowIncapacity_eq_S12
import Theorems.hex_9c.hex_15.Thm_ShadowIncapacity_corollary_S1

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open ShadowIncapacity
open Matrix
open scoped ComplexOrder Kronecker BigOperators

namespace S13W

/-! ## Part G: Stinespring maps -/

section G

open ShadowTomography.QuantumLB (vnEntropy)
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K]
  [DecidableEq K]

lemma sMap_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (y y' : Y) :
    stinespringMap W M y y' = ∑ k, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y', k) a') := by
  simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]

lemma sComp_apply (W : Matrix (Y × K) X ℂ) (M : Op X) (k k' : K) :
    stinespringComp W M k k' = ∑ y, ∑ a, ∑ a', W (y, k) a * M a a' * star (W (y, k') a') := by
  simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

lemma sMap_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringMap W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sMap_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sComp_linear (W : Matrix (Y × K) X ℂ) : IsCLinear (stinespringComp W) := by
  refine ⟨fun M N => ?_, fun c M => ?_⟩
  · ext y y'
    simp only [sComp_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · ext y y'
    simp only [sComp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun a' _ => by ring)))

lemma sMap_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringMap W) := by
  intro M
  have h1 : (stinespringMap W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sComp_tp (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsTP (stinespringComp W) := by
  intro M
  have h1 : (stinespringComp W M).trace = (W * M * Wᴴ).trace := by
    simp only [stinespringComp, WildeQIT.partialTraceLeft, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

lemma sMap_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringMap W) := by
  intro r M hM
  let V : K → Matrix (Fin r × Y) (Fin r × X) ℂ := fun k =>
    Matrix.of fun p q => if p.1 = q.1 then W (p.2, k) q.2 else 0
  have h : ampR (stinespringMap W) M = ∑ k, V k * M * (V k)ᴴ := by
    ext ⟨s, y⟩ ⟨s', y'⟩
    simp only [ampR, Matrix.of_apply, sMap_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hM.mul_mul_conjTranspose_same (V k))

lemma sComp_cp (W : Matrix (Y × K) X ℂ) : IsCP (stinespringComp W) := by
  intro r M hM
  let V : Y → Matrix (Fin r × K) (Fin r × X) ℂ := fun y =>
    Matrix.of fun p q => if p.1 = q.1 then W (y, p.2) q.2 else 0
  have h : ampR (stinespringComp W) M = ∑ y, V y * M * (V y)ᴴ := by
    ext ⟨s, k⟩ ⟨s', k'⟩
    simp only [ampR, Matrix.of_apply, sComp_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [ite_mul, Finset.sum_mul, Finset.sum_ite_eq, Finset.mul_sum]
    rw [Finset.sum_eq_single s' (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp only [if_true]
    exact Finset.sum_comm
  rw [h]
  exact Matrix.posSemidef_sum _ (fun y _ => hM.mul_mul_conjTranspose_same (V y))

lemma sMap_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) : IsChannel (stinespringMap W) :=
  ⟨sMap_linear W, sMap_cp W, sMap_tp W hW⟩

lemma sComp_channel (W : Matrix (Y × K) X ℂ) (hW : Wᴴ * W = 1) :
    IsChannel (stinespringComp W) :=
  ⟨sComp_linear W, sComp_cp W, sComp_tp W hW⟩

end G

/-! ## Part J: the qutrit channel as a Stinespring map -/

section J

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

lemma kraus0 (y a : Fin 3) : krausΛ 0 y a =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y = a then 1 else 0) := by
  simp [krausΛ, Matrix.one_apply]

lemma krausS (μ y a : Fin 3) : krausΛ μ.succ y a = (1 / 2 : ℂ) * levi μ y a := by
  simp [krausΛ, epsOp]

lemma s_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

lemma s_sq' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma s_two : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma star_s : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
  Complex.conj_ofReal _

lemma iso_isometry : isoΛᴴ * isoΛ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, isoΛ, Matrix.of_apply]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [h1, h2, h3]
  simp only [kraus0, krausS, star_mul', star_s]
  fin_cases i <;> fin_cases i' <;> simp [levi, Matrix.one_apply] <;> ring_nf <;>
    simp [s_sq, s_sq', s_two] <;> norm_num

lemma sMap_iso : stinespringMap isoΛ = Λ := by
  funext X
  ext y y'
  rw [sMap_apply]
  simp only [isoΛ, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [h1, h2, h3]
  simp only [kraus0, krausS, star_mul', star_s]
  fin_cases y <;> fin_cases y' <;>
    simp [Λ, levi, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> ring_nf <;>
    simp [s_sq, s_sq', s_two] <;> ring_nf

lemma sComp_iso : stinespringComp isoΛ = Λc := by
  funext X
  ext a b
  rw [sComp_apply]
  simp only [Λc, isoΛ, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

lemma Λ_one : Λ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Λ, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;>
    norm_num

lemma Λc_one : Λc 1 = Matrix.diagonal ![3 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  rw [← sComp_iso]
  ext a b
  rw [sComp_apply]
  simp only [isoΛ, Matrix.of_apply, Fin.sum_univ_three, Matrix.one_apply]
  refine Fin.cases ?_ (fun μ => ?_) a <;> refine Fin.cases ?_ (fun ν => ?_) b <;>
    simp only [kraus0, krausS, star_mul', star_s] <;>
    (try fin_cases μ) <;> (try fin_cases ν) <;>
    simp [levi, Matrix.diagonal_apply] <;>
    (try ring_nf) <;> (try simp [s_sq, s_sq', s_two]) <;> (try norm_num)

lemma Λ_channel : IsChannel Λ := by
  rw [← sMap_iso]; exact sMap_channel isoΛ iso_isometry

lemma Λc_channel : IsChannel Λc := by
  rw [← sComp_iso]; exact sComp_channel isoΛ iso_isometry

lemma Λ_one_pd : (Λ 1).PosDef := by
  rw [Λ_one]; exact Matrix.PosDef.one

lemma Λc_one_pd : (Λc 1).PosDef := by
  rw [Λc_one, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp <;> norm_num

end J

end S13W

open BenyOreshkov.AQEC (stinespringMap stinespringComp)

theorem solution :
    (∀ n : ℕ, 1 ≤ n → ∀ (r : ℕ) (ρ σ : Op (Fin r × (Fin n → Fin 3))),
      IsDensity ρ → IsDensity σ → SuppLE ρ σ →
        relEnt (ampR (tensorPow Λ n) ρ) (ampR (tensorPow Λ n) σ) ≤
          relEnt (ampR (tensorPow Λc n) ρ) (ampR (tensorPow Λc n) σ)) ∧
    (∀ n : ℕ, 1 ≤ n → P1 (tensorPow Λ n) = 0 ∧ Q1 (tensorPow Λ n) = 0) ∧
    Pcap Λ = 0 ∧ Qcap Λ = 0 := by
  have hΛ := S13W.Λ_channel
  have hΛc := S13W.Λc_channel
  have hJ := lemma_S11
  have hsh : CompleteShadowing Λc Λ := by
    refine ⟨Jsh, ?_⟩
    have htfae := proposition_S4 Λ Λc hΛ hΛc Jsh hJ.1 hJ.2.1 hJ.2.2.2.2.1
    exact (htfae.out 0 2).mpr proposition_S12.2
  have hcbkm : CBKM Λc Λ := theorem_S5 Λ Λc hΛ hΛc S13W.Λ_one_pd S13W.Λc_one_pd hsh
  have hcre : CRE Λc Λ := lemma_S2 Λc Λ hΛc hΛ S13W.Λc_one_pd S13W.Λ_one_pd hcbkm
  have hcor := corollary_S1 isoΛ S13W.iso_isometry
    (by rw [S13W.sMap_iso, S13W.sComp_iso]; exact hcre)
  rw [S13W.sMap_iso] at hcor
  exact ⟨fun n hn r ρ σ hρ hσ hs => eq_S12.2 Λc Λ hΛc hΛ hcre n hn r ρ σ hρ hσ hs, hcor⟩
