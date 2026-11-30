-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_local_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:31:28.461631+00:00
-- url     : https://prove2.me/submissions/acbdac23-680a-4555-a62a-ed6ccf0048af

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Theorems.hex_92.hex_f1.Thm_GroundTheory_Arith_SchemeCoh_exists_local_generator
import Theorems.hex_fc.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_mem
import Theorems.hex_91.hex_7c.Thm_GroundTheory_Arith_SchemeCoh_affine_fromSpec_specializes_iff
import Theorems.hex_4b.hex_e8.Thm_GroundTheory_Arith_SchemeCoh_affine_height_eq_one
import Theorems.hex_42.hex_90.Thm_GroundTheory_Arith_SchemeCoh_affine_ord_eq_one
import Theorems.hex_54.hex_01.Thm_GroundTheory_Arith_SchemeCoh_affine_ord_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (x : X) (Y : PrimeDivisor X) (hYx : Y.point ⤳ x) :
    ∃ (U : X.Opens) (_ : Nonempty U) (a : Γ(X, U)), x ∈ U ∧
      Y.ord (X.germToFunctionField U a) = 1 ∧
      ∀ Z : PrimeDivisor X, Z.point ⤳ x → Z ≠ Y → Z.ord (X.germToFunctionField U a) = 0 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  set p := hU.primeIdealOf ⟨x, hxU⟩
  have hpx : hU.fromSpec p = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hmem : ∀ Z : PrimeDivisor X, Z.point ⤳ x → Z.point ∈ U :=
    fun Z hZ => hZ.mem_open U.isOpen hxU
  have hq : ∀ Z : PrimeDivisor X, ∀ hZ : Z.point ⤳ x,
      hU.fromSpec (hU.primeIdealOf ⟨Z.point, hmem Z hZ⟩) = Z.point :=
    fun Z hZ => hU.fromSpec_primeIdealOf ⟨Z.point, hmem Z hZ⟩
  have hle : ∀ Z : PrimeDivisor X, ∀ hZ : Z.point ⤳ x,
      (hU.primeIdealOf ⟨Z.point, hmem Z hZ⟩).asIdeal ≤ p.asIdeal := fun Z hZ =>
    (affine_fromSpec_specializes_iff hU _ p).mp (by rw [hq Z hZ, hpx]; exact hZ)
  have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, affine_fromSpec_mem hU p⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p (affine_fromSpec_mem hU p)
  have := IsLocallyFactorial.ufm_stalk (X := X) (hU.fromSpec p)
  obtain ⟨a, haq, hgen, huniq⟩ := exists_local_generator p.asIdeal
    (X.presheaf.stalk (hU.fromSpec p)) (hle Y hYx)
    (affine_height_eq_one hU Y _ (hq Y hYx))
  refine ⟨U, hne, a, hxU, ?_, ?_⟩
  · refine affine_ord_eq_one hU Y _ (hq Y hYx) haq fun b hb => ?_
    obtain ⟨c, t, ht, hbt⟩ := hgen b hb
    exact ⟨c, t, fun h => ht (hle Y hYx h), hbt⟩
  · intro Z hZx hZY
    refine affine_ord_eq_zero hU Z _ (hq Z hZx) fun haZ => hZY ?_
    have h := huniq _ inferInstance (hle Z hZx) (affine_height_eq_one hU Z _ (hq Z hZx)) haZ
    have h2 : hU.primeIdealOf ⟨Z.point, hmem Z hZx⟩ = hU.primeIdealOf ⟨Y.point, hmem Y hYx⟩ :=
      PrimeSpectrum.ext h
    apply PrimeDivisor.point_injective
    rw [← hq Z hZx, ← hq Y hYx, h2]
end GroundTheory.Arith.SchemeCoh
