-- Prove2me | solution 2 for GlobalTheory.Mean4O.isIntegral_toAlgNumbers
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:39:20.591922+00:00
-- url     : https://prove2.me/submissions/54f0a275-ba13-422f-b1e2-8daaa7ce7ec0

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
theorem _root_.solution {F : Type} [Field F] [CharZero F]
    (φ : F →+* (algebraicClosure ℚ ℂ)) : φ.IsIntegral := by
  intro x
  have hx : IsIntegral ℚ x := by
    have h1 : IsAlgebraic ℚ (x : ℂ) := by
      first
      | exact mem_algebraicClosure_iff.mp x.2
      | exact mem_algebraicClosure_iff'.mp x.2
      | simpa using x.2
    exact (isIntegral_algHom_iff (algebraicClosure ℚ ℂ).val
      (algebraicClosure ℚ ℂ).val.toRingHom.injective).mp h1.isIntegral
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (algebraMap ℚ F), hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : φ.comp (algebraMap ℚ F) = algebraMap ℚ (algebraicClosure ℚ ℂ) := RingHom.ext_rat _ _
  rw [e]; exact hp
