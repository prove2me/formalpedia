-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_cc065c4435ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:06:52.241345+00:00
-- url     : https://prove2.me/submissions/0400856e-bb3f-46b0-8d2f-88dc78a93410

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Theorems.hex_ac.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_aeval_eq_coordProd_mul_8c8eec419337
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_bd.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionHorizontal_proof_31ee685b3cb6
import Theorems.hex_f2.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlg_proof_423e3e86fe1e
import Theorems.hex_b3.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_proof_2fa9ef6b5246
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.Inter.PullbackElimination
theorem _root_.solution {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {n : ℕ}
    (hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)) (hQ : IsArithVar (imageZ v P') (n + 1))
    {g : MRing ι'} {d : K' → ℕ} (hg : IsMultiHomog g d) (hgP : g ∉ P')
    (c : ∀ k', ι' k') (hc : ∀ k', (X ⟨k', c k'⟩ : MRing ι') ∉ P') :
    ∃ (r : ℕ) (a : ℕ → MRing ι), a 0 ∉ imageZ v P' ∧
      ∑ i ∈ Finset.range (r + 1),
        rename v (a i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) ∈ P' := by
  classical
  have : P'.IsPrime := hP'.2.1.1
  have hQp : (imageZ v P').IsPrime := Ideal.IsPrime.comap _
  let ιB : MRing ι' →+* FractionRing (MRing ι' ⧸ P') :=
    (algebraMap (MRing ι' ⧸ P') (FractionRing (MRing ι' ⧸ P'))).comp (Ideal.Quotient.mk P')
  have hιB : ∀ f, ιB f = 0 ↔ f ∈ P' := fun f => by
    simp only [ιB, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (MRing ι' ⧸ P') (FractionRing (MRing ι' ⧸ P'))),
      Ideal.Quotient.eq_zero_iff_mem]
  let φA : MRing ι ⧸ imageZ v P' →+* FractionRing (MRing ι' ⧸ P') :=
    Ideal.Quotient.lift (imageZ v P') (ιB.comp (rename v).toRingHom) (fun f hf => (hιB _).mpr hf)
  have hφA : ∀ f, φA (Ideal.Quotient.mk _ f) = ιB (rename v f) := fun f => rfl
  let _ : Algebra (MRing ι ⧸ imageZ v P') (FractionRing (MRing ι' ⧸ P')) := φA.toAlgebra
  have halg : ∀ f, algebraMap (MRing ι ⧸ imageZ v P') (FractionRing (MRing ι' ⧸ P'))
      (Ideal.Quotient.mk _ f) = ιB (rename v f) := fun f => rfl
  let y' : (Σ k', ι' k') → FractionRing (MRing ι' ⧸ P') := fun p => ιB (X p)
  have haeval : ∀ f : MRing ι', aeval y' f = ιB f := fun f => by
    have e : (aeval y' : MRing ι' →ₐ[ℤ] _).toRingHom = ιB :=
      MvPolynomial.ringHom_ext (fun a => by simp) (fun p => by simp [y'])
    exact congrArg (fun φ : MRing ι' →+* _ => φ f) e
  have hyc : ∀ k', y' ⟨k', c k'⟩ ≠ 0 := fun k' h => hc k' ((hιB _).mp h)

  have hρ : ∀ q : Σ k', ι' k', IsAlgebraic (MRing ι ⧸ imageZ v P') (y' q / y' ⟨q.1, c q.1⟩) := by
    intro q
    obtain ⟨m, Aj, a, -, hlead, hrel⟩ :=
      BlockRatioAlg.proof K ι K' ι' κ v P' n hv hP' hQ q ⟨q.1, c q.1⟩ rfl (hc q.1)
    refine ⟨∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ) (Ideal.Quotient.mk (imageZ v P') (Aj j)), ?_, ?_⟩
    · intro h0
      have hcoeff : (∑ j : Fin (m + 1), Polynomial.monomial (j : ℕ)
          (Ideal.Quotient.mk (imageZ v P') (Aj j))).coeff m = Ideal.Quotient.mk _ (Aj (Fin.last m)) := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last m)]
        · simp
        · intro j _ hj
          rw [Polynomial.coeff_monomial, if_neg]
          intro h
          exact hj (Fin.ext (by simpa using h))
        · simp
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact hlead (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff.symm)
    · have h := (hιB _).mpr hrel
      simp only [map_sum, map_mul, map_pow] at h
      have hne := pow_ne_zero m (hyc q.1)
      apply (mul_left_inj' hne).mp
      rw [zero_mul, map_sum, Finset.sum_mul, ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
      rw [Polynomial.aeval_monomial, halg]
      have e : (y' q / y' ⟨q.1, c q.1⟩) ^ (j : ℕ) * y' ⟨q.1, c q.1⟩ ^ (j : ℕ) = y' q ^ (j : ℕ) := by
        rw [← mul_pow, div_mul_cancel₀ _ (hyc q.1)]
      rw [← pow_sub_mul_pow (y' ⟨q.1, c q.1⟩) hj]
      change _ = ιB (rename v (Aj j)) * y' q ^ (j : ℕ) * y' ⟨q.1, c q.1⟩ ^ (m - j : ℕ)
      linear_combination (ιB (rename v (Aj j)) * y' ⟨q.1, c q.1⟩ ^ (m - j : ℕ)) * e

  have hγ : IsAlgebraic (MRing ι ⧸ imageZ v P') (aeval (fun p => y' p / y' ⟨p.1, c p.1⟩) g) := by
    have : ∀ f : MRing ι', aeval (fun p => y' p / y' ⟨p.1, c p.1⟩) f ∈
        Subalgebra.algebraicClosure (MRing ι ⧸ imageZ v P') (FractionRing (MRing ι' ⧸ P')) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C]
        have e : algebraMap ℤ (FractionRing (MRing ι' ⧸ P')) a =
            algebraMap (MRing ι ⧸ imageZ v P') (FractionRing (MRing ι' ⧸ P')) (a : MRing ι ⧸ imageZ v P') := by
          simp
        rw [e]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hρ i)
    exact this g
  have hT := aeval_eq_coordProd_mul hg c y' hyc
  have hTne : (∏ k', y' ⟨k', c k'⟩ ^ d k') ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k' _ => pow_ne_zero _ (hyc k')
  have hγne : aeval (fun p => y' p / y' ⟨p.1, c p.1⟩) g ≠ 0 := by
    intro h
    apply hgP
    rw [← hιB, ← haeval, hT, h, mul_zero]
  obtain ⟨q, hq0, hq⟩ := hγ.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hγne)
  obtain ⟨q₀, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk (imageZ v P')) Ideal.Quotient.mk_surjective q
  refine ⟨q₀.natDegree, fun i => q₀.coeff i, ?_, ?_⟩
  · intro h
    apply hq0
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem.mpr h]
  · have hsum : ∑ i ∈ Finset.range (q₀.natDegree + 1),
        ιB (rename v (q₀.coeff i)) * aeval (fun p => y' p / y' ⟨p.1, c p.1⟩) g ^ i = 0 := by
      rw [← hq, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, Algebra.smul_def, halg]
    have hιT : ιB (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') = ∏ k', y' ⟨k', c k'⟩ ^ d k' := by
      simp only [map_prod, map_pow, y']
    rw [← hιB, map_sum]
    calc ∑ i ∈ Finset.range (q₀.natDegree + 1),
          ιB (rename v (q₀.coeff i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (q₀.natDegree - i)))
        = ∑ i ∈ Finset.range (q₀.natDegree + 1), (∏ k', y' ⟨k', c k'⟩ ^ d k') ^ q₀.natDegree *
            (ιB (rename v (q₀.coeff i)) * aeval (fun p => y' p / y' ⟨p.1, c p.1⟩) g ^ i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ q₀.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [map_mul, map_mul, map_pow, map_pow, ← haeval g, hT, hιT, mul_pow,
            ← pow_sub_mul_pow (∏ k', y' ⟨k', c k'⟩ ^ d k') hi']
          ring
      _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
end GroundTheory.Heights₂.Heights.Inter.PullbackElimination
