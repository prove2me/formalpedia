-- Prove2me | solution 1 for GlobalTheory.ZH.exists_cen_ofAffine_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:37.373652+00:00
-- url     : https://prove2.me/submissions/1ce5fe96-70cd-417a-8caf-3216d8eb2925

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
variable (o Ω : Type) [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {o Ω}
namespace GlobalTheory.ZH
theorem _root_.solution {p : ℕ} [Fact p.Prime] (φ : o →+* PadicAlgCl p) (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (hinj : Function.Injective φ) {U : (RatModel.ofAffine o Ω o).Z.Opens}
    (hU : (U : Set (RatModel.ofAffine o Ω o).Z).Nonempty) :
    ∃ (z : _) (y : Sp (OO p) ⟶ (RatModel.ofAffine o Ω o).Z), (RatModel.ofAffine o Ω o).Cen U z y := by
  let σ : o →+* OO p := φ.codRestrict (OO p).toSubring fun b => (mem_OO_iff _).2 (hφ b)
  refine ⟨_, spMap σ, rfl, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨u, hu⟩ := hU
  refine Specializes.mem_open ?_ U.isOpen hu
  refine (PrimeSpectrum.le_iff_specializes _ _).1 fun a ha => ?_
  have h1 : φ a ∈ w.asIdeal := ha
  rw [@Ideal.eq_bot_of_prime _ _ w.asIdeal w.isPrime, Ideal.mem_bot, map_eq_zero_iff φ hinj] at h1
  exact h1 ▸ zero_mem _
end GlobalTheory.ZH
