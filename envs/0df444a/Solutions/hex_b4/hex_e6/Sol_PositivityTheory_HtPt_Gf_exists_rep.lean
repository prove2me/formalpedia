-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:02.104279+00:00
-- url     : https://prove2.me/submissions/07278f52-91d6-4220-849f-5fa0ce07ec41

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Theorems.hex_51.hex_eb.Thm_PositivityTheory_HtPt_Gf_hom_iff
import Theorems.hex_80.hex_f0.Thm_PositivityTheory_HtPt_Gf_hom_add
import Theorems.hex_f1.hex_b6.Thm_PositivityTheory_HtPt_Gf_hom_nat_mul
import Theorems.hex_0c.hex_81.Thm_PositivityTheory_HtPt_Gf_hom_zero
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_2a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_weight_blockWeight_3721b3973afe
import Theorems.hex_c7.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chart_form_7a9a4f7ad469


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open GroundTheory.Heights₂.Heights.NumbersDVR (blockWeight bundleIdx pairProjCoord projCoord segreVec)
open GroundTheory.Heights₂.Heights.Bridge (isMultiHomog_iff weight_blockWeight)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution [CharZero Ω] {y : (Σ k, J k) → Ω} {p : ℕ} [hp : Fact p.Prime] {o : Type} [CommRing o]
    [Algebra o Ω]
    (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω))
    {s : ∀ k, J k} (hs : mseg y s ≠ 0) {x : Ω} (hx : x ∈ chartRing o (mseg y) s) :
    ∃ (n d : ℕ) (g : MRing J), ¬ p ∣ n ∧ IsMultiHomog g (fun _ => d) ∧ n * x * mseg y s ^ d = aeval y g := by
  classical
  obtain ⟨d, U, hU, e⟩ := GroundTheory.Heights₂.Heights.NumbersDVR.GenericProjClosureDivisor.chart_form (O := o) (Φ := Ω)
    (M := 0) (M' := 0) y (Pi.basisFun Ω (Fin 0)) Fin.elim0 Fin.elim0 Fin.elim0 s hs hx
  change aeval _ U = x * mseg y s ^ d at e
  set z := pairProjCoord (Φ := Ω) (M := 0) (M' := 0) y (Pi.basisFun Ω (Fin 0)) Fin.elim0 Fin.elim0 Fin.elim0
  have hz : ∀ v, aeval y (dropVar v) = z v := by
    rintro ⟨_ | _ | k, i⟩
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · simp [dropVar, z, pairProjCoord, projCoord]
  let w : (Σ o, bundleIdx (bundleIdx J 0) 0 o) → K → ℕ := fun v k => blockWeight _ v (some (some k))
  have hw : ∀ v, IsWeightedHomogeneous (blockWeight J) (dropVar v) (w v) := by
    rintro ⟨_ | _ | k, i⟩
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · have : w ⟨some (some k), i⟩ = blockWeight J ⟨k, i⟩ := by
        funext j
        simp [w, blockWeight, Pi.single_apply]
      rw [this]
      exact isWeightedHomogeneous_X ℤ (blockWeight J) ⟨k, i⟩
  suffices H : ∃ (n : ℕ) (g : MRing J), ¬ p ∣ n ∧ IsMultiHomog g (fun _ => d) ∧ n * aeval z U = aeval y g by
    obtain ⟨n, g, h1, h2, h3⟩ := H
    exact ⟨n, d, g, h1, h2, by rw [mul_assoc, ← e, h3]⟩
  rw [U.as_sum, map_sum]
  refine Finset.sum_induction _
    (fun u : Ω => ∃ (n : ℕ) (g : MRing J), ¬ p ∣ n ∧ IsMultiHomog g (fun _ => d) ∧ n * u = aeval y g) ?_ ?_ ?_
  · rintro u v ⟨n, g, h1, h2, h3⟩ ⟨n', g', h1', h2', h3'⟩
    refine ⟨n * n', n' * g + n * g', fun h => (hp.out.dvd_mul.1 h).elim h1 h1',
      hom_add (hom_nat_mul _ h2) (hom_nat_mul _ h2'), ?_⟩
    simp only [map_add, map_mul, map_natCast, ← h3, ← h3']
    push_cast; ring
  · exact ⟨1, 0, hp.out.not_dvd_one, hom_zero _, by simp⟩
  · intro m hm
    obtain ⟨a, b, hb, hab⟩ := (ho _).1 ⟨coeff m U, rfl⟩
    have hb0 : (b : Ω) ≠ 0 := by
      rw [Nat.cast_ne_zero]; rintro rfl; exact hb (dvd_zero _)
    refine ⟨b, C a * ∏ v ∈ m.support, dropVar v ^ m v, hb, ?_, ?_⟩
    · rw [hom_iff]
      have h := (IsWeightedHomogeneous.prod (R := ℤ) (w := blockWeight J) m.support
        (fun v => dropVar v ^ m v) (fun v => m v • w v) (fun v _ => (hw v).pow _)).C_mul a
      have e : (∑ v ∈ m.support, m v • w v) = fun _ => d := by
        funext k
        have := congrFun (hU (mem_support_iff.1 hm)) (some (some k))
        rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply] at this
        rw [Finset.sum_apply]
        exact this
      rwa [e] at h
    · rw [aeval_monomial, hab, map_mul, map_prod]
      simp only [map_pow, hz, Finsupp.prod, eq_intCast, map_intCast]
      field_simp
end PositivityTheory.HtPt.Gf
