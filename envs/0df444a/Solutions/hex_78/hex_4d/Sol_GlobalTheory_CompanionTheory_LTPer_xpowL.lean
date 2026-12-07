-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.xpowL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:31:05.93848+00:00
-- url     : https://prove2.me/submissions/3bb202e4-fdee-44db-ab68-a3fc7aff96bc

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_4e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
import Definitions.hex_55.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicSumExists
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_isIntegral_padicInt_iff_norm_le_one
import Theorems.hex_68.hex_12.Thm_GroundTheory_PAdicHodge_WittTilt_norm_p_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer
namespace GlobalTheory.CompanionTheory.LTPer
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (K' : IntermediateField ℚ_[l] (Om l)) (x : Om l),
    x ∈ K' → ‖((x : Om l) : ℂ_[l])‖ < 1 →
    ∃ (N : ℕ) (y : Om l), 0 < N ∧ y ∈ K' ∧ IsIntegral ℤ_[l] y ∧ x ^ N = (l : Om l) * y := by
  intro l _ K' x hx h1
  rw [PadicComplex.norm_extends] at h1
  have hl0 : (l : Om l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hlp : 0 < ‖(l : Om l)‖ := norm_pos_iff.2 hl0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hlp h1
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exfalso
      have hle : ‖(l : Om l)‖ ≤ 1 := by
        rw [← map_natCast (algebraMap ℚ_[l] (Om l)), PadicAlgCl.norm_extends]
        exact Padic.norm_p_lt_one.le
      rw [pow_zero] at hN
      exact absurd hN (not_lt.2 hle)
    · exact h
  refine ⟨N, x ^ N / (l : Om l), hNpos, ?_, ?_, ?_⟩
  · refine div_mem (pow_mem hx N) ?_
    exact natCast_mem K' l
  · rw [GlobalTheory.isIntegral_padicInt_iff_norm_le_one, norm_div, norm_pow]
    exact (div_le_one hlp).2 hN.le
  · field_simp
end GlobalTheory.CompanionTheory.LTPer
