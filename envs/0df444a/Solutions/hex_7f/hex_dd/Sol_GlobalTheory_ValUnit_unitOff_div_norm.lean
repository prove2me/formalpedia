-- Prove2me | solution 1 for GlobalTheory.ValUnit.unitOff_div_norm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:03:01.499576+00:00
-- url     : https://prove2.me/submissions/f4d52143-8fb8-4595-a544-f84261bea477

import Mathlib
import Definitions.hex_99.hex_3e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CentralInvolutionRing
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_39.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRamifiedPlacesHeckeCharacter
import Definitions.hex_ee.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowEqSpan
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_inv_lemma {q : ℕ} {u : ℂ} (hu : UnitOff q u) : UnitOff q u⁻¹ := by
  unfold UnitOff at hu ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  exact ⟨inv_ne_zero hu0, m, hu2, by rwa [inv_inv]⟩
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_mul_lemma {q : ℕ} {u w : ℂ} (hu : UnitOff q u) (hw : UnitOff q w) :
    UnitOff q (u * w) := by
  unfold UnitOff at hu hw ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  obtain ⟨hw0, n, hw1, hw2⟩ := hw
  refine ⟨mul_ne_zero hu0 hw0, m + n, ?_, ?_⟩
  · have e : (q : ℂ) ^ (m + n) * (u * w) = ((q : ℂ) ^ m * u) * ((q : ℂ) ^ n * w) := by ring
    rw [e]
    exact hu1.mul hw1
  · have e : (q : ℂ) ^ (m + n) * (u * w)⁻¹ = ((q : ℂ) ^ m * u⁻¹) * ((q : ℂ) ^ n * w⁻¹) := by
      rw [mul_inv]
      ring
    rw [e]
    exact hu2.mul hw2
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_conj_lemma {q : ℕ} {u : ℂ} (hu : UnitOff q u) : UnitOff q (starRingEnd ℂ u) := by
  unfold UnitOff at hu ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  refine ⟨(map_ne_zero _).2 hu0, m, ?_, ?_⟩
  · have h := map_isIntegral_int (starRingEnd ℂ) hu1
    simpa [map_mul, map_pow, map_natCast] using h
  · have h := map_isIntegral_int (starRingEnd ℂ) hu2
    simpa [map_mul, map_pow, map_natCast, map_inv₀] using h
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem isIntegral_natCast_lemma (q : ℕ) : IsIntegral ℤ (q : ℂ) := by
  have h := (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (q : ℤ)))
  simpa using h
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_of_pow_lemma {q : ℕ} {u : ℂ} {N : ℕ} (hN : 0 < N) (hu : UnitOff q (u ^ N)) :
    UnitOff q u := by
  unfold UnitOff at hu ⊢
  obtain ⟨hu0, m, hu1, hu2⟩ := hu
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hu0' : u ≠ 0 := fun h => hu0 (by rw [h, zero_pow (Nat.succ_ne_zero N')])
  refine ⟨hu0', m, ?_, ?_⟩
  · apply IsIntegral.of_pow (Nat.succ_pos N')
    have e : ((q : ℂ) ^ m * u) ^ (N' + 1) = (q : ℂ) ^ (m * N') * ((q : ℂ) ^ m * u ^ (N' + 1)) := by ring
    rw [e]
    exact ((isIntegral_natCast_lemma q).pow _).mul hu1
  · apply IsIntegral.of_pow (Nat.succ_pos N')
    have e : ((q : ℂ) ^ m * u⁻¹) ^ (N' + 1) =
        (q : ℂ) ^ (m * N') * ((q : ℂ) ^ m * (u ^ (N' + 1))⁻¹) := by
      rw [← inv_pow]
      ring
    rw [e]
    exact ((isIntegral_natCast_lemma q).pow _).mul hu2
end GlobalTheory.ValUnit
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
private theorem unitOff_norm_lemma {q : ℕ} {u : ℂ} (hu : UnitOff q u) : UnitOff q ((‖u‖ : ℝ) : ℂ) := by
  have hsq : ((‖u‖ : ℝ) : ℂ) ^ 2 = u * starRingEnd ℂ u := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h2 : UnitOff q (((‖u‖ : ℝ) : ℂ) ^ 2) := by
    rw [hsq]
    exact unitOff_mul_lemma hu (unitOff_conj_lemma hu)
  exact unitOff_of_pow_lemma (by norm_num) h2
end GlobalTheory.ValUnit
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory GlobalTheory.ValUnit
open GlobalTheory.IndefiniteRowSideFullHecke.CentralInvolutionRing GlobalTheory.ChiUnit Formalism.L2.Host
theorem solution {q : ℕ} {z : ℂ} (hz : UnitOff q z) : UnitOff q (z / (‖z‖ : ℂ)) := by
  rw [div_eq_mul_inv]
  exact unitOff_mul_lemma hz (unitOff_inv_lemma (unitOff_norm_lemma hz))
