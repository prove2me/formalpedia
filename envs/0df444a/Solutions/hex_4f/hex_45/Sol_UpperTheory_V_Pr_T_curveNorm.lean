-- Prove2me | solution 1 for UpperTheory.V.Pr.T.curveNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:37:05.514941+00:00
-- url     : https://prove2.me/submissions/99f98f56-e4c7-42bd-b7e7-8de2d52ef273

import Mathlib
import Definitions.hex_4c.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveDVR
import Definitions.hex_52.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRingEquivPowerSeriesOfComplete
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Theorems.hex_69.hex_31.Thm_GlobalTheory_ArcAvoid_exists_ringEquiv_powerSeries_of_complete
import Theorems.hex_43.hex_fc.Thm_UpperTheory_V_Pr_T_curveDVR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Polynomial Matrix
private theorem UpperTheory.V.Pr.T.curveNorm_coeffField {A : Type} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Finite (IsLocalRing.ResidueField A)]
    (p : ℕ) [Fact p.Prime] [CharP A p] :
    ∃ ι : IsLocalRing.ResidueField A →+* A,
      Function.Surjective ((IsLocalRing.residue A).comp ι) := by
  letI : Algebra (ZMod p) A := ZMod.algebra A p
  haveI : Algebra.FormallySmooth (ZMod p) (IsLocalRing.ResidueField A) := by
    haveI : Module.Finite (ZMod p) (IsLocalRing.ResidueField A) := Module.Finite.of_finite
    haveI : Algebra.FormallyEtale (ZMod p) (IsLocalRing.ResidueField A) :=
      Algebra.FormallyEtale.of_isSeparable _ _
    infer_instance
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (R := ZMod p) (A := IsLocalRing.ResidueField A) (I := IsLocalRing.maximalIdeal A)
    (AlgHom.id (ZMod p) (IsLocalRing.ResidueField A))
  refine ⟨g.toRingHom, fun y => ⟨y, ?_⟩⟩
  exact AlgHom.congr_fun hg y
end

set_option autoImplicit false
open Polynomial Matrix
namespace UpperTheory.V.Pr.T
theorem _root_.solution :
    ∀ {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Finite (IsLocalRing.ResidueField R)]
      (p : ℕ) [Fact p.Prime] [CharP R p], ringKrullDim R = 1 →
      ∃ (k : Type) (_ : Field k) (_ : Finite k) (f : R →+* PowerSeries k),
        Function.Injective f ∧ IsLocalHom f ∧ f.Finite := by
  intro R _ _ _ _ _ _ p _ _ hdim
  obtain ⟨A, _, _, _, f, hc, hfin, hinj, hloc, hf⟩ := UpperTheory.V.Pr.T.curveDVR (R := R) p hdim
  haveI : CharP A p := charP_of_injective_ringHom hinj p
  obtain ⟨ι, hι⟩ := UpperTheory.V.Pr.T.curveNorm_coeffField (A := A) p
  obtain ⟨e, -⟩ := GlobalTheory.ArcAvoid.exists_ringEquiv_powerSeries_of_complete ι hι
  refine ⟨IsLocalRing.ResidueField A, inferInstance, hfin,
    (e.symm : A →+* PowerSeries _).comp f, e.symm.injective.comp hinj, ?_, ?_⟩
  · haveI : IsLocalHom (e.symm : A →+* PowerSeries (IsLocalRing.ResidueField A)) :=
      isLocalHom_equiv e.symm |>.1 |> fun h => ⟨h⟩
    exact RingHom.isLocalHom_comp _ _
  · exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp hf
end UpperTheory.V.Pr.T
