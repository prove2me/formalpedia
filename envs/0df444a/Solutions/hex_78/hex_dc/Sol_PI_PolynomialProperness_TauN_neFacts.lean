-- Prove2me | solution 1 for PI.PolynomialProperness.TauN.neFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:24.9922+00:00
-- url     : https://prove2.me/submissions/b3422bb3-6bb2-48c7-9075-e7305627a9f2

import Definitions.hex_8d.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_TauDefs
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_2f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_HermitianXiOrthogonal
import Theorems.hex_78.hex_aa.Thm_PI_PolynomialProperness_TauN_nEich_mulVec
import Theorems.hex_08.hex_2a.Thm_PI_PolynomialProperness_TauN_herm_xi_zero
import Theorems.hex_9f.hex_36.Thm_PI_PolynomialProperness_TauN_xiV_hi
import Theorems.hex_5f.hex_cb.Thm_PI_PolynomialProperness_TauN_hermitian_xi_orthogonal
import Theorems.hex_d0.hex_eb.Thm_PI_PolynomialProperness_TauN_T_ne
import Theorems.hex_d7.hex_7f.Thm_Formalism_FourierDecayAlt_P_B2x4_Hpk_herm
import Theorems.hex_d6.hex_e6.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_left
import Theorems.hex_79.hex_50.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_right
import Theorems.hex_8e.hex_b2.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_left
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_26.hex_be.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_symm
import Theorems.hex_e1.hex_f9.Thm_Formalism_FourierDecayAlt_P_B2x4_mem_UH_of_herm
import Theorems.hex_3a.hex_fc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_left
import Theorems.hex_d2.hex_6a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_right
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_5c.hex_d8.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_symm
import Theorems.hex_b6.hex_03.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_mem_UH_of_herm
import Theorems.hex_ba.hex_ec.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.TauN
namespace PI.PolynomialProperness.TauN
theorem _root_.solution : NEFacts := by
  intro k r z hz ξ
  have hT := T_ne hz
  have hH := GBasic.Hpk_herm k r
  have hc : star ((1 : ℂ) / ((Tz k r z : ℝ) : ℂ)) = (1 : ℂ) / ((Tz k r z : ℝ) : ℂ) := by
    simp [Complex.star_def]
  have h2 : star ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by
    simp [Complex.star_def]
  have hzW : ∀ i : Fin (2 * r + k + 1), r + k < i.val → z i = 0 := fun i hi => hz.1 i (Or.inr hi)
  have hξW : ∀ i : Fin (2 * r + k + 1), r + k < i.val → xiV k r ξ i = 0 :=
    fun i hi => xiV_hi k r ξ i (by omega)
  have hξξ : herm (Hpk k r) (xiV k r ξ) (xiV k r ξ) = 0 := herm_xi_zero k r _ hξW ξ
  have hξz : herm (Hpk k r) (xiV k r ξ) z = 0 := hermitian_xi_orthogonal k r hz.1 ξ
  have hzξ : herm (Hpk k r) z (xiV k r ξ) = 0 := herm_xi_zero k r z hzW ξ
  have hzz : herm (Hpk k r) z z = -((Tz k r z : ℝ) : ℂ) := by
    have hs := Formalism.FourierDecayAlt.P.B2x4.herm_symm (Hpk k r) hH z z
    apply Complex.ext
    · simp [Tz]
    · have him := congrArg Complex.im hs
      simp only [Complex.star_def, Complex.conj_im] at him
      rw [Complex.neg_im, Complex.ofReal_im, neg_zero]
      linarith
  have hn : ∀ u, nEich k r z ξ *ᵥ u = u +
      (-((1 : ℂ) / ((Tz k r z : ℝ) : ℂ) * herm (Hpk k r) u z) +
        (1 : ℂ) / ((Tz k r z : ℝ) : ℂ) * ((1 : ℂ) / 2) * herm (Hpk k r) u (xiV k r ξ)) • xiV k r ξ +
      ((1 : ℂ) / ((Tz k r z : ℝ) : ℂ) * herm (Hpk k r) u (xiV k r ξ)) • z := by
    intro u
    rw [nEich_mulVec]
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hfix : ∀ p : Fin r → ℂ, nEich k r z ξ *ᵥ xiV k r p = xiV k r p := by
    intro p
    rw [nEich_mulVec, hermitian_xi_orthogonal k r hz.1 p, herm_xi_zero k r _ (fun i hi => xiV_hi k r p i (by omega)) ξ]
    simp
  have hentry : ∀ (M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (i j : Fin (2 * r + k + 1)),
      M i j = (M *ᵥ Pi.single j 1) i := by
    intro M i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hxe : ∀ a : Fin r, xiV k r (Pi.single a 1) = Pi.single (eI k r a) 1 := by
    intro a
    funext l
    unfold xiV
    by_cases hl : l.val < r
    · rw [dif_pos hl]
      by_cases h : l = eI k r a
      · have e : (⟨l.val, hl⟩ : Fin r) = a := Fin.ext (by show l.val = a.val; rw [h]; rfl)
        rw [e, h, Pi.single_eq_same, Pi.single_eq_same]
      · have e : (⟨l.val, hl⟩ : Fin r) ≠ a := fun e => h (Fin.ext (by show l.val = a.val; rw [← e]))
        rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne h]
    · have h' : l ≠ eI k r a := by
        intro h
        apply hl
        rw [h]
        exact a.isLt
      rw [dif_neg hl, Pi.single_eq_of_ne h']
  refine ⟨?_, hfix, ?_⟩
  · simp only [Nset, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_⟩
    · apply Formalism.FourierDecayAlt.P.TwoByOneBlock.mem_UH_of_herm
      intro u v
      have hξv : herm (Hpk k r) (xiV k r ξ) v = star (herm (Hpk k r) v (xiV k r ξ)) :=
        (Formalism.FourierDecayAlt.P.B2x4.herm_symm (Hpk k r) hH v (xiV k r ξ)).symm
      have hzv : herm (Hpk k r) z v = star (herm (Hpk k r) v z) :=
        (Formalism.FourierDecayAlt.P.B2x4.herm_symm (Hpk k r) hH v z).symm
      rw [hn u, hn v]
      simp only [Formalism.FourierDecayAlt.P.B2x4.herm_add_left, Formalism.FourierDecayAlt.P.B2x4.herm_add_right,
        Formalism.FourierDecayAlt.P.B2x4.herm_smul_left, Formalism.FourierDecayAlt.P.B2x4.herm_smul_right, hξξ, hξz, hzξ, hzz, hξv, hzv,
        star_add, star_neg, star_mul', hc, h2]
      field_simp
      ring
    · intro a i _
      rw [hentry (nEich k r z ξ) i (eI k r a), ← hxe, hfix, hxe, Pi.single_apply]
    · intro i j hj1 hj2 hi
      rw [hentry (nEich k r z ξ) i j, hn]
      have h0 : herm (Hpk k r) (Pi.single j 1 : Fin (2 * r + k + 1) → ℂ) (xiV k r ξ) = 0 :=
        herm_xi_zero k r _ (fun l hl => by
          rw [Pi.single_eq_of_ne]
          intro e
          rw [e] at hl
          omega) ξ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, zero_mul, add_zero,
        xiV_hi k r ξ i hi, Pi.single_apply]
  · rw [nEich_mulVec, hzz, hzξ]
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
end PI.PolynomialProperness.TauN
