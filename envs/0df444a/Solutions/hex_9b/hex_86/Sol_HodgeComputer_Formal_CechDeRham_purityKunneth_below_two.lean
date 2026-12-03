-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.purityKunneth_below_two
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:34.709139+00:00
-- url     : https://prove2.me/submissions/43fd0774-17d4-4180-aaf2-68818d63c5a2

import Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section BelowTwoHelpers

variable {K : Type u} [CommRing K]

private lemma H_subsingleton_of_obj_subsingleton (C : KComplex.{u, v} K) (n : ℤ)
    [Subsingleton (C.obj n)] : Subsingleton (C.H n) := by
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  congr 1
  exact Subtype.ext (Subsingleton.elim x.1 y.1)

end BelowTwoHelpers

section BelowTwo

variable {K : Type u} [CommRing K]

/-- If `U.ι^* : H^0(X) → H^0(U)` is bijective and `U.ι^* : H^1(X) → H^1(U)` is injective, then
`H^p_{X \ U}(X) = 0` for all `p < 2`. -/
theorem H_dR_support_vanish_below_two {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (h0 : Function.Bijective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 0))
    (h1 : Function.Injective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 1)) :
    ∀ p : ℤ, p < 2 → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p) := by
  let CovX := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU U.ι CovX
  let CovU := hex.choose
  let ρ := hex.choose_spec.choose
  let hρ := hex.choose_spec.choose_spec
  let φ := pullbackChainMap (f := U.ι) (sY := sX) rfl CovU CovX ρ hρ
  have hφ0 : Function.Bijective (φ.mapH 0) := by
    rw [H_dR_pullback_eq_pullbackChainMap (f := U.ι) (sY := sX) rfl hU hX CovU CovX ρ hρ 0] at h0
    have h' := (Function.Bijective.of_comp_iff' (H_dR_equiv (U.ι ≫ sX) hU CovU 0).bijective _).mp h0
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sX hX CovX 0).symm.bijective).mp h'
  have hφ1 : Function.Injective (φ.mapH 1) := by
    rw [H_dR_pullback_eq_pullbackChainMap (f := U.ι) (sY := sX) rfl hU hX CovU CovX ρ hρ 1] at h1
    have h' : Function.Injective ((φ.mapH 1).comp (H_dR_equiv sX hX CovX 1).symm.toLinearMap) :=
      (Function.Injective.of_comp_iff (H_dR_equiv (U.ι ≫ sX) hU CovU 1).injective _).mp h1
    intro x y hxy
    have hx : ((φ.mapH 1).comp (H_dR_equiv sX hX CovX 1).symm.toLinearMap)
        (H_dR_equiv sX hX CovX 1 x) =
        ((φ.mapH 1).comp (H_dR_equiv sX hX CovX 1).symm.toLinearMap)
          (H_dR_equiv sX hX CovX 1 y) := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact hxy
    exact (H_dR_equiv sX hX CovX 1).injective (h' hx)
  intro p hp
  change Subsingleton ((KComplex.fib φ).H p)
  cases p with
  | negSucc k =>
    have hsub : Subsingleton ((KComplex.fib φ).obj (Int.negSucc k)) :=
      KComplex.fib_isNatSupported φ (cechDeRhamComplex_isNatSupported sX CovX)
        (cechDeRhamComplex_isNatSupported (U.ι ≫ sX) CovU) k
    exact @H_subsingleton_of_obj_subsingleton _ _ (KComplex.fib φ) (Int.negSucc k) hsub
  | ofNat m =>
    have hm : m = 0 ∨ m = 1 := by change (m : ℤ) < 2 at hp; omega
    rcases hm with rfl | rfl
    · refine ⟨fun x y => ?_⟩
      rw [← sub_eq_zero]
      set z := x - y
      have hproj : (KComplex.fibProj φ).mapH 0 z = 0 :=
        hφ0.1 (by rw [map_zero]; exact (KComplex.fib_exact_at_A φ 0 _).mpr ⟨z, rfl⟩)
      obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib φ 0 z).mp hproj
      have hneg : Subsingleton ((cechDeRhamComplex (U.ι ≫ sX) CovU).obj ((0 : ℤ) - 1)) := by
        have h01 : (0 : ℤ) - 1 = Int.negSucc 0 := rfl
        rw [h01]
        exact cechDeRhamComplex_isNatSupported (U.ι ≫ sX) CovU 0
      have hHneg : Subsingleton ((cechDeRhamComplex (U.ι ≫ sX) CovU).H ((0 : ℤ) - 1)) :=
        @H_subsingleton_of_obj_subsingleton _ _ _ _ hneg
      have hb0 : b = 0 := @Subsingleton.elim _ hHneg b 0
      rw [← hb, hb0, map_zero]
    · refine ⟨fun x y => ?_⟩
      rw [← sub_eq_zero]
      set z := x - y
      have hproj : (KComplex.fibProj φ).mapH 1 z = 0 :=
        hφ1 (by rw [map_zero]; exact (KComplex.fib_exact_at_A φ 1 _).mpr ⟨z, rfl⟩)
      obtain ⟨b, hb⟩ := (KComplex.fib_exact_at_fib φ 1 z).mp hproj
      obtain ⟨a, ha⟩ := hφ0.2 b
      rw [← hb]
      exact (KComplex.fib_exact_at_B φ 1 b).mpr ⟨a, ha⟩

end BelowTwo

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.PurityKunnethBelowTwoProp.{u} :=
  @HodgeComputer.CechDeRham.H_dR_support_vanish_below_two.{u}
