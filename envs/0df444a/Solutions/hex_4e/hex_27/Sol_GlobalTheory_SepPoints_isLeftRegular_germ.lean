-- Prove2me | solution 1 for GlobalTheory.SepPoints.isLeftRegular_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:34:13.37286+00:00
-- url     : https://prove2.me/submissions/5e32167b-2955-4a98-a1d1-31672d183421

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_1e.hex_1d.Thm_GlobalTheory_SepPoints_isIrreducible_fibre
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_ThickeningClosed_noZeroDivisors_fiber
import Theorems.hex_91.hex_bd.Thm_GlobalTheory_eq_zero_of_flat_of_forall_fiber
import Theorems.hex_02.hex_75.Thm_GlobalTheory_localizedModule_mk_one_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {X Y : Scheme.{0}}
namespace GlobalTheory.SepPoints
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] [GeometricallyIntegral f] {D : X.Opens}
    (hD : MeetsFibres f D) (V : X.Opens) (a : Γ(X, V)) (ha : D ⊓ V ≤ X.basicOpen a) (x : X)
    (hx : x ∈ V) : IsLeftRegular (gs (𝟙 X) x V a) := by
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := V) (x := x) hx
  have hUV : U ≤ V := hUV
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  let _ : Algebra R Γ(X, U) := φ.hom.toAlgebra
  have hflat : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have : Module.Flat R Γ(X, U) := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hflat
  have hf : ∀ p, IsIntegral (f.fiber p) := fun p => inferInstance
  let a' : Γ(X, U) := (X.presheaf.map (homOfLE hUV).op).hom a
  have reg : IsRegular a' := by
    refine isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_left.2 fun b hb => ?_)
    refine eq_zero_of_flat_of_forall_fiber (A := R) (B := Γ(X, U)) (L := Γ(X, U))
      (fun p _ => haveI := hf p; ThickeningClosed.noZeroDivisors_fiber f hU.fromSpec hφ p) fun q _ => ?_
    obtain ⟨z, hz, hzp⟩ := hD (f (hU.fromSpec q))
    obtain ⟨y, hy, hyU, hyD⟩ := (isIrreducible_fibre f (f (hU.fromSpec q))).2 U D U.2 D.2
      ⟨hU.fromSpec q, rfl, (Set.ext_iff.1 hU.range_fromSpec _).1 ⟨q, rfl⟩⟩ ⟨z, hzp, hz⟩
    have hya : y ∈ X.basicOpen a' := by
      rw [Scheme.basicOpen_res]
      exact ⟨hyU, ha ⟨hyD, hUV hyU⟩⟩
    obtain ⟨q', rfl⟩ := (Set.ext_iff.1 hU.range_fromSpec y).2 hyU
    have hq' : a' ∉ q'.asIdeal := (SetLike.ext_iff.1 (hU.fromSpec_preimage_basicOpen a') q').1 hya
    refine ⟨q', ?_, (@localizedModule_mk_one_eq_zero_iff _ _ _ _ _ _ q'.2 _).2 ⟨a', hq', hb⟩⟩
    have h1 : (hU.fromSpec ≫ f) q' = (hU.fromSpec ≫ f) q := hy
    rw [← hφ] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
    IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have h := Module.Flat.isSMulRegular_of_isRegular (M := X.presheaf.stalk x) reg
  rw [← gs_res (𝟙 X) x hUV hxU, gs_eq _ x U hxU]
  exact h
end GlobalTheory.SepPoints
