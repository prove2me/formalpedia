-- Prove2me | solution 1 for GlobalTheory.AbLaw.restrict_eq_zero_of_X_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:33:03.98217+00:00
-- url     : https://prove2.me/submissions/986742a1-9e7a-4f7b-976f-df82e1c8db66

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_96.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChartStatement
import Definitions.hex_85.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsXPowSmulEqZeroOfEqXSubOneSmul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory
open GlobalTheory.AbLaw
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R)) {H : LB Y}
  {m : ℕ} (s : Fin (m + 1) → LB.Sec H) (M : LB Y)
namespace GlobalTheory.AbLaw
theorem _root_.solution (i : Fin (m + 1)) (k : ℕ) : ∀ (n : ℤ)
    (a : SecOnR f (tw M H n) ⊤), (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) R) ^ k •
      GrSum.of (operatorsCommute_mulSec f s M ⊤) n a = 0 →
    SecOnR.restrict f _ (le_top : nonzeroLocus (s i) ≤ ⊤) a = 0 := by
  induction k with
  | zero =>
    intro n a h
    rw [pow_zero, one_smul, map_eq_zero_iff _ (GrSum.of_injective _ n)] at h
    rw [h, map_zero]
  | succ k ih =>
    intro n a h
    rw [pow_succ, mul_smul, GrSum.X_smul_of] at h
    have e := ih _ _ h
    refine (map_eq_zero_iff _ (SecOnR.mulSec_bijective f (M := M) n (s i) le_rfl).1).1 ?_
    exact (SecOn.mulSec_restrict (s i) le_top a).trans e
end GlobalTheory.AbLaw
