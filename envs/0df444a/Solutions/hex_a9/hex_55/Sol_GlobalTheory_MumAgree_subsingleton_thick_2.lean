-- Prove2me | solution 2 for GlobalTheory.MumAgree.subsingleton_thick
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:32:49.152187+00:00
-- url     : https://prove2.me/submissions/3a5ccbc1-9654-4a56-a3c3-b04125fca6c7

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_75.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOpenPartGroupSchemeProductMap
import Definitions.hex_f8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenPartProductMapIrreducibleFibres
import Definitions.hex_d1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPoint
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_2f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianThickeningHomEqOfEqOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.MumAgree
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] (e : ℕ) :
    Subsingleton (Spec (CommRingCat.of (R ⧸ maximalIdeal R ^ (e + 1)))) := by
  have key : ∀ P : PrimeSpectrum (R ⧸ maximalIdeal R ^ (e+1)),
      P.asIdeal = (maximalIdeal R).map (Ideal.Quotient.mk _) := by
    intro P
    haveI hp : (P.asIdeal.comap (Ideal.Quotient.mk (maximalIdeal R ^ (e+1)))).IsPrime :=
      Ideal.comap_isPrime _ _
    have h1 : maximalIdeal R ^ (e+1) ≤ P.asIdeal.comap (Ideal.Quotient.mk _) := by
      intro z hz
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hz]
    have h2 : maximalIdeal R ≤ P.asIdeal.comap (Ideal.Quotient.mk _) := Ideal.IsPrime.le_of_pow_le h1
    have h3 := (maximalIdeal.isMaximal R).eq_of_le hp.ne_top h2
    exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm.trans (congrArg (Ideal.map _) h3.symm)
  exact ⟨fun x y => PrimeSpectrum.ext ((key x).trans (key y).symm)⟩
