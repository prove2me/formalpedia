-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.flag_frame_point_dimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:24.445241+00:00
-- url     : https://prove2.me/submissions/441e888e-f75b-4980-b44e-b72450634fef

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
import Definitions.hex_da.hex_48.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagFramePointDimension
import Theorems.hex_17.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Num_genNum_linear
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Num_genNum_mul_expand
import Theorems.hex_cb.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Num_hsymm_dualRoots_triv_numZero
import Theorems.hex_a5.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Num_psum_eq_sum_hsymm_neg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_95.hex_d9.Thm_PositivityTheory_HtPt_Pflag_genNum_hsymm
import Theorems.hex_04.hex_d2.Thm_PositivityTheory_HtPt_Pflag_genNum_neg
import Theorems.hex_1c.hex_01.Thm_PositivityTheory_HtPt_Pflag_isHomogeneous_hsymm_real
import Theorems.hex_74.hex_8b.Thm_PositivityTheory_HtPt_Pflag_length_classList_of_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : NumericalSegre.Statement → ∀ (F : Type) [Field F] (Ω : Type) [Field Ω] [Algebra F Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (e : ℕ), IsMultiProjPrime (pointIdeal F y) → ringKrullDim (MRing ι F ⧸ pointIdeal F y) = ((e + Fintype.card K : ℕ) : WithBot ℕ∞) → ∀ (N : ℕ) (w : Module.Basis (Fin N) Ω (Fin N → Ω)) (b : Fin N → K → ℤ), IsFlagFrame y (scaledTrivBundle F (segreVec y) N (one_ne_zero (α := Ω))) w b → ∀ k : ℕ, 1 ≤ k → ∀ Q : List (K → ℤ), Q.length + k = e → genNum F (pointIdeal F y) b (∑ i, X i ^ k) Q = 0 := by
  intro hS F _ Ω _ _ K _ _ ι _ y e hP hdim N w b hb k hk Q hQ
  obtain ⟨R, hR, hsum⟩ := psum_eq_sum_hsymm_neg N k hk
  rw [hsum, (genNum_linear F K ι (Fin N) (pointIdeal F y) b Q).2.2.1]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨ha1, hak⟩ := Finset.mem_Icc.mp ha
  rw [genNum_mul_expand]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hlen : (classList b μ).length = k - a :=
    PositivityTheory.HtPt.Pflag.length_classList_of_hom b (hR a) hμ
  have hl : a + (classList b μ ++ Q).length = e := by
    rw [List.length_append, hlen]
    omega
  rw [PositivityTheory.HtPt.Pflag.genNum_neg F K ι (pointIdeal F y) e hP hdim b _ a
      (PositivityTheory.HtPt.Pflag.isHomogeneous_hsymm_real N a) _ hl,
    PositivityTheory.HtPt.Pflag.genNum_hsymm,
    hsymm_dualRoots_triv_numZero hS F Ω K ι y e hP hdim N w b hb a ha1 _ hl]
  simp
end _root_.GlobalTheory.CompanionTheory.Relay
