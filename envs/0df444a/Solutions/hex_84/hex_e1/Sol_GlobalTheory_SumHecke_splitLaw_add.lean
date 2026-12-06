-- Prove2me | solution 1 for GlobalTheory.SumHecke.splitLaw_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:22.971955+00:00
-- url     : https://prove2.me/submissions/1e2e046d-6049-4f3b-863f-133398c4baf2

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d4.hex_04.Thm_GlobalTheory_SumHecke_cut_exists
import Theorems.hex_45.hex_28.Thm_GlobalTheory_SumHecke_cut_mul
import Theorems.hex_8f.hex_03.Thm_GlobalTheory_SumHecke_cut_supp
import Theorems.hex_38.hex_05.Thm_GlobalTheory_SumHecke_det_parts
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_SumHecke_exists_detAt
import Theorems.hex_3b.hex_95.Thm_GlobalTheory_SumHecke_idem_det
import Theorems.hex_56.hex_bd.Thm_GlobalTheory_SumHecke_isHalf_add_left
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SumHecke
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
set_option maxHeartbeats 1600000
theorem solution (hW : IsWeilDatumO ψ S T χS χT om) {a b : AE D} (ha : a * a = a) (hb : b * b = b)
    (hac : a * cA D a = 0) (hbc : b * cA D b = 0) (hab : a * b = 0) (habc : a * cA D b = 0)
    (la : SplitLaw ψ χS χT om a) (lb : SplitLaw ψ χS χT om b) : SplitLaw ψ χS χT om (a + b) := by
  intro g x hg hx
  have cc := @GlobalTheory.DualPairCheck.cA_cA D
  have ha' : cA D a * cA D a = cA D a := by rw [← RingHom.map_mul, ha]
  have hb' : cA D b * cA D b = cA D b := by rw [← RingHom.map_mul, hb]
  have hab' : cA D a * cA D b = 0 := by rw [← RingHom.map_mul, hab, RingHom.map_zero]
  have hcab : cA D a * b = 0 := by
    have := congrArg (cA D) habc
    rwa [RingHom.map_mul, cc, RingHom.map_zero] at this
  have ea : (a + cA D a) * (a + cA D a) = a + cA D a := by linear_combination ha + ha' + 2 * hac
  have eb : (b + cA D b) * (b + cA D b) = b + cA D b := by linear_combination hb + hb' + 2 * hbc
  have eab : (a + cA D a) * (b + cA D b) = 0 := by linear_combination hab + hab' + habc + hcab
  obtain ⟨g₁, hg₁⟩ := cut_exists S g _ ea (by rw [RingHom.map_add, cc, add_comm])
  obtain ⟨g₂, hg₂⟩ := cut_exists S g _ eb (by rw [RingHom.map_add, cc, add_comm])
  have hgg : g = g₁ * g₂ := by
    refine Subtype.ext (Units.ext ?_)
    show mt S g = mt S g₁ * mt S g₂
    rw [hg₁, hg₂, cut_mul _ _ eab]
    ext i j
    have := hg i j
    rw [RingHom.map_add, Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -this
  obtain ⟨x₁, hx₁⟩ := exists_detAt ha S g₁
  obtain ⟨x₂, hx₂⟩ := exists_detAt hb S g₂
  obtain ⟨r₁, hr₁, l₁⟩ := la g₁ x₁ (fun i j => by rw [hg₁]; exact cut_supp ea _ i j) hx₁
  obtain ⟨r₂, hr₂, l₂⟩ := lb g₂ x₂ (fun i j => by rw [hg₂]; exact cut_supp eb _ i j) hx₂
  have hxx : x = x₁ * x₂ := by
    refine Units.ext (det_parts hab hx hx₁ hx₂ ?_ ?_)
    · rw [hg₁]
      exact idem_det ha (by rw [mul_add, ha, hac, add_zero]) _
    · rw [hg₂]
      exact idem_det hb (by rw [mul_add, hb, hbc, add_zero]) _
  refine ⟨r₁ * r₂, mul_pos hr₁ hr₂, fun ℓ hℓ f hf => ?_⟩
  rw [RingHom.map_add] at hℓ
  have e1 : om (g, 1) f = om (g₁, 1) (om (g₂, 1) f) := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, ← hgg]
  rw [e1, l₁ ℓ (fun u hu => hℓ u (isHalf_add_left hab' hu)) _ (hW.om_pres _ _ hf),
    l₂ ℓ (fun u hu => hℓ u (by rw [add_comm]; exact isHalf_add_left (by rw [mul_comm, hab']) hu)) _ hf, hxx]
  simp only [splitFacO, map_mul, map_one, mul_one, mul_inv, Circle.coe_mul, Complex.ofReal_mul]
  ring
