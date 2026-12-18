-- Prove2me | solution 1 for GlobalTheory.ConcatStep.log_le_of_mul_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:57.605506+00:00
-- url     : https://prove2.me/submissions/6087ee81-ed94-4269-92f3-5bf55c3464fe

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LetterHeightDifferenceBounded
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_50.hex_30.Thm_GlobalTheory_IsKroneckerChar_ne_one
import Theorems.hex_86.hex_1a.Thm_GlobalTheory_ShFam_Pad_LieScale_one_le_norm_natCast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.ShFam.Pad.LieScale GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ConcatStep
namespace GlobalTheory.ConcatStep
theorem _root_.solution {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] {p N : ℕ} (hp : p.Prime)
    (hpC : ‖(p : C)‖ = (p : ℝ)⁻¹) (hN : N ≠ 0) {a : ℝ} (h1 : 1 ≤ a) (ha : a * ‖(N : C)‖ ≤ 1) :
    Real.log a ≤ if p ∈ N.primeFactors then Real.log N else 0 := by
  split_ifs with h
  · obtain ⟨e, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
    have h3 := one_le_norm_natCast hp hpC hb
    have hb1 : (1 : ℝ) ≤ b := by
      have : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hpp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
    refine Real.log_le_log (by linarith) ?_
    rw [hab, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hpC, inv_pow] at ha
    rw [hab, Nat.cast_mul, Nat.cast_pow]
    have h4 : a * ((p : ℝ) ^ e)⁻¹ ≤ 1 := by
      refine le_trans ?_ ha
      gcongr
      exact le_mul_of_one_le_right (by positivity) h3
    rw [← div_eq_mul_inv, div_le_one hpp] at h4
    nlinarith
  · have hd : ¬ p ∣ N := fun hd => h (Nat.mem_primeFactors.2 ⟨hp, hd, hN⟩)
    have h3 := one_le_norm_natCast hp hpC hd
    exact Real.log_nonpos (by linarith) (by nlinarith)
end GlobalTheory.ConcatStep
