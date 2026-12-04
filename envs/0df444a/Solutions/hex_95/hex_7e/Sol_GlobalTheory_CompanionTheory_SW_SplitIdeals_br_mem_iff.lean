-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SplitIdeals.br_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:57:50.161901+00:00
-- url     : https://prove2.me/submissions/f07cf0c9-9778-4f46-a5b4-832ccfdbd87d

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_a4.hex_97.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_repr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
theorem _root_.solution (Rs : Subring K) (B : Module.Basis (Fin 2) K A) (hB0 : B 0 = 1) (e : K)
    (h2 : (2 : K) ≠ 0) (he : e ≠ 0) (heR : e ∈ Rs) (heR' : e⁻¹ ∈ Rs) (h2R : (2 : K)⁻¹ ∈ Rs)
    (a b : K) : (∀ j, B.repr (br (B 1) e a b) j ∈ Rs) ↔ a ∈ Rs ∧ b ∈ Rs := by
  obtain ⟨h0, h1⟩ := br_repr B hB0 e a b
  constructor
  · intro h
    have m0 := h 0
    have m1 := h 1
    rw [h0] at m0
    rw [h1] at m1
    have ea : a = (a + b) / 2 + (a - b) / (2 * e) * e := by field_simp; ring
    have eb : b = (a + b) / 2 - (a - b) / (2 * e) * e := by field_simp; ring
    refine ⟨?_, ?_⟩
    · rw [ea]; exact Rs.add_mem m0 (Rs.mul_mem m1 heR)
    · rw [eb]; exact Rs.sub_mem m0 (Rs.mul_mem m1 heR)
  · rintro ⟨ha, hb⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [h0, div_eq_mul_inv]; exact Rs.mul_mem (Rs.add_mem ha hb) h2R
    · rw [h1, div_eq_mul_inv, mul_inv]
      exact Rs.mul_mem (Rs.sub_mem ha hb) (Rs.mul_mem h2R heR')
end GlobalTheory.CompanionTheory.SW.SplitIdeals
