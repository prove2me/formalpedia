-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.AdmissibleLieWords.ubl_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:49:16.502862+00:00
-- url     : https://prove2.me/submissions/8f9c9838-8bb8-4c7f-834d-870482a2dcb4

import Definitions.hex_b5.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DminStarPd
import Definitions.hex_a8.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffIteratedFDerivBounded
import Theorems.hex_86.hex_88.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_dmin_pd
import Theorems.hex_d5.hex_16.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_fdb
import Theorems.hex_82.hex_28.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_poly
import Theorems.hex_c7.hex_b5.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_ubl_prod
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section fac
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end fac
section cut
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
private lemma contDiff_of_isPolyDeg {N κ : ℕ} {P : Matrix (Fin N) (Fin N) ℂ → ℂ} (hP : U.IsPolyDeg κ P) :
    ContDiff ℝ ∞ P := by
  obtain ⟨q, -, hq⟩ := hP
  rw [show P = fun g => MvPolynomial.eval (Sum.elim (fun x => g x.1 x.2)
    (fun x => star (g x.1 x.2))) q from funext hq]
  clear hq
  induction q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    rcases i with x | x
    · exact contDiff_apply_apply ℝ ℂ x.1 x.2
    · exact Complex.conjCLE.contDiff.comp (contDiff_apply_apply ℝ ℂ x.1 x.2)
private lemma exists_bound_iteratedFDeriv_cutoff_normSq {χ₀ : ℝ → ℝ} (hχ : C6.IsCut0 χ₀) (de : ℝ) (j : ℕ) :
    ∃ B : ℝ, ∀ y : ℂ,
      ‖iteratedFDeriv ℝ j (fun y : ℂ => ((χ₀ (Complex.normSq y / de) : ℝ) : ℂ)) y‖ ≤ B := by
  obtain ⟨hs, ⟨δ, hδ, h0⟩, h1⟩ := hχ
  set Φ : ℂ → ℂ := fun y => ((χ₀ (Complex.normSq y / de) : ℝ) : ℂ) with hΦdef
  have hns : ContDiff ℝ ∞ (fun y : ℂ => Complex.normSq y) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hΦ : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp (hs.comp (hns.div_const de))
  have hc : Continuous (iteratedFDeriv ℝ j Φ) :=
    hΦ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (by exact_mod_cast le_top))
  have hconst : ∀ (c x y : ℂ), iteratedFDeriv ℝ j (fun _ : ℂ => c) x =
      iteratedFDeriv ℝ j (fun _ : ℂ => c) y := by
    intro c x y
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [iteratedFDeriv_zero_eq_comp]
    · rw [iteratedFDeriv_const_of_ne hj.ne']
      rfl
  obtain ⟨c, R, hR0, hloc⟩ : ∃ c : ℂ, ∃ R : ℝ, 0 ≤ R ∧
      ∀ y : ℂ, R < ‖y‖ → Φ =ᶠ[nhds y] fun _ => c := by
    rcases le_or_gt de 0 with hde | hde
    · refine ⟨0, 0, le_rfl, fun y _ => Filter.Eventually.of_forall fun z => ?_⟩
      have hz : Complex.normSq z / de ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg z) hde
      show ((χ₀ (Complex.normSq z / de) : ℝ) : ℂ) = 0
      rw [h0 _ (by linarith)]
      simp
    · refine ⟨1, de + 1, by linarith, fun y hy => ?_⟩
      have hopen : IsOpen {z : ℂ | de + 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hy] with z hz
      have hz' : de + 1 < ‖z‖ := hz
      have hn : de ≤ Complex.normSq z := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg z]
      have h1' : 1 ≤ Complex.normSq z / de := by
        rw [le_div_iff₀ hde]
        linarith
      show ((χ₀ (Complex.normSq z / de) : ℝ) : ℂ) = 1
      rw [h1 _ h1']
      simp
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have y0n : ‖((R + 1 : ℝ) : ℂ)‖ = R + 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨B, fun y => ?_⟩
  rcases le_or_gt ‖y‖ (R + 1) with hy | hy
  · exact hB y (by rw [mem_closedBall_zero_iff]; exact hy)
  · have e1 := ((hloc y (by linarith)).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
    have e2 := ((hloc ((R + 1 : ℝ) : ℂ) (by rw [y0n]; linarith)).iteratedFDeriv
      (𝕜 := ℝ) j).eq_of_nhds
    rw [e1, hconst c y ((R + 1 : ℝ) : ℂ), ← e2]
    exact hB _ (by rw [mem_closedBall_zero_iff, y0n])
end cut
end Formalism.FourierDecayAlt.P.AdmissibleLieWords
end
end

set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.AdmissibleLieWords
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {χ₀ : ℝ → ℝ} (hχ : C6.IsCut0 χ₀) (de : ℝ) (L : Finset (Fin (r + 2)))
    (n : ℕ) : UBL (fun g => ((C6.chiAll D χ₀ de L g : ℝ) : ℂ)) (GV k r) n 0 (2 * r + 2) := by
  have hSG : GV k r ⊆ GV k r := subset_rfl
  have e0 : (fun g => ((C6.chiAll D χ₀ de L g : ℝ) : ℂ)) =
      fun g => ∏ l ∈ L, ((χ₀ (Complex.normSq (Dmin k r D.z D.z' g l) / de) : ℝ) : ℂ) := by
    funext g
    simp [C6.chiAll]
  rw [e0]
  apply ubl_prod hSG L
  intro l _
  obtain ⟨C, hC0, hC⟩ := (ubl_poly (dmin_pd k r D.z D.z' l) (GV k r) hSG n 0).1
  have hns : ContDiff ℝ ∞ (fun y : ℂ => Complex.normSq y) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ubl_fdb (fun g => Dmin k r D.z D.z' g l) (contDiff_of_isPolyDeg (dmin_pd k r D.z D.z' l)) (GV k r) hSG
    Set.univ (fun _ _ => trivial) (2 * r + 2) n C ?_
    (fun y : ℂ => ((χ₀ (Complex.normSq y / de) : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hχ.1.comp (hns.div_const de))) (fun j => ?_)
  · intro w hw hne g hg
    refine (hC w hw g hg).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC0
    apply pow_le_pow_right₀ (gN_ge_one hg)
    have hl : 1 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    simpa using Nat.le_mul_of_pos_right (2 * r + 2) hl
  · obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_cutoff_normSq hχ de j
    exact ⟨B, fun y _ => hB y⟩
end Formalism.FourierDecayAlt.P.AdmissibleLieWords
