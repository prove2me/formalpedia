-- Prove2me | solution 1 for GlobalTheory.DualUnitGerm.primeSpectrum_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:20:15.813526+00:00
-- url     : https://prove2.me/submissions/a371de3e-f661-48da-9306-286bf01c59aa

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SubsingletonSpDualNumber
import Definitions.hex_f4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitEqOfGermEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualUnitGerm
theorem _root_.solution (k : Type) [Field k] : Subsingleton (PrimeSpectrum (DualNumber k)) := by
  have key : ∀ (P : PrimeSpectrum (DualNumber k)) (x : DualNumber k),
      x ∈ P.asIdeal ↔ x.fst = 0 := by
    intro P x
    constructor
    · intro hx
      by_contra h0
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (IsUnit.mk0 _ h0)))
    · intro h0
      have hx : x = DualNumber.eps * (TrivSqZeroExt.inl x.snd : DualNumber k) := by
        ext <;> simp [h0]
      have he : (DualNumber.eps : DualNumber k) ∈ P.asIdeal :=
        P.isPrime.mem_of_pow_mem 2 (by simp [pow_two, DualNumber.eps_mul_eps])
      rw [hx]; exact P.asIdeal.mul_mem_right _ he
  constructor
  intro P Q
  exact PrimeSpectrum.ext (Ideal.ext fun x => (key P x).trans (key Q x).symm)
