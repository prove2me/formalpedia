-- Prove2me | solution 1 for GlobalTheory.FamRep.exists_hasTh_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:23:19.902039+00:00
-- url     : https://prove2.me/submissions/3f3f909f-4476-4e75-b07e-f9874a6c5064

import Mathlib
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescentStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaIdealFamilyUniversalProperty
import Theorems.hex_27.hex_e3.Thm_GlobalTheory_FamRep_spMap_surj
import Theorems.hex_da.hex_87.Thm_GlobalTheory_T_hasThetaConstants_ring_baseChange
import Theorems.hex_f5.hex_de.Thm_GlobalTheory_ThetaLocal_exists_hasTh
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S : Scheme.{0}} {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {s : S ⟶ Sp o}
namespace GlobalTheory.FamRep
theorem _root_.solution (hL : Out.Laws) (hL2 : Out.Laws2) (ho : Odd N') (t : TObj g (N' ^ 2) J b s)
    (K : Type) [Field K] (y : Sp K ⟶ S) : ∃ v, t.HasTh y v := by
  obtain ⟨R, _, x, v, hx, hp, hv⟩ := ThetaLocal.exists_hasTh hL hL2 o g N' J b S s t ho (y (IsLocalRing.closedPoint K))
  have hr : Set.range y ⊆ Set.range x := by
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum K) q (IsLocalRing.closedPoint K)]
  obtain ⟨ρ, hρ⟩ := spMap_surj (IsOpenImmersion.lift x y hr)
  have := GlobalTheory.T.hasThetaConstants_ring_baseChange hL2 o g N' J b S s t R K ρ x v hv
  rw [hρ, IsOpenImmersion.lift_fac] at this
  exact ⟨_, this⟩
end GlobalTheory.FamRep
