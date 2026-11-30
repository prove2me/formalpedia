-- Prove2me | solution 1 for GlobalTheory.BasePairs.eq_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:01:13.031017+00:00
-- url     : https://prove2.me/submissions/515eef07-0be9-4b1d-b250-f36672c89b36

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {n r : ℕ} (D : TopData n r)
namespace GlobalTheory.BasePairs
theorem _root_.solution {l : ℕ} (h1 : D.T1 l) (h3 : D.T3 l) (i : ZMod n) (hi : D.ty i = LType.Bd) (u : ℤ)
    (hu : u ∈ D.Ut i) (a : ℕ) (ha : (a : ℤ) ≤ D.wst i) (hd : (l : ℤ) ∣ (a : ℤ) - (u + -D.w i)) :
    (a : ℤ) = u + -D.w i := by
  have hw := D.lowBd i hi (D.w i) (Multiset.mem_add.2 (Or.inr (mem_block.2 ⟨le_rfl, by have := D.one_le_letterBlockLength; omega⟩)))
  have hl := h1 i
  rw [TopData.wst] at ha
  have low : u ∈ D.lows i + block (D.w i) D.t → (a : ℤ) = u + -D.w i := fun h => by
    have := D.lowBd i hi u h
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    omega
  rcases Multiset.mem_add.1 hu with hu | hu
  · rcases Multiset.mem_add.1 hu with hu | hu
    · exact low (Multiset.mem_add.2 (Or.inl hu))
    · refine absurd ?_ (h3 i u hu ((D.h i : ℤ) - D.w i - a) (by omega) (by omega))
      rw [TopData.cloudRes, hi]
      refine (Int.modEq_iff_dvd.2 ?_).symm
      convert hd using 1
      ring
  · exact low (Multiset.mem_add.2 (Or.inr hu))
end GlobalTheory.BasePairs
