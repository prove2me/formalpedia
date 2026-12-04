-- Prove2me | solution 1 for GlobalTheory.ThetaDetCompare.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:34.301152+00:00
-- url     : https://prove2.me/submissions/942b7247-1db7-4d0e-b0e3-dcb65955f157

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_32.hex_2b.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FirstOrderRigidityLevel
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsSymplecticFamilySpan
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_ThetaCoord_pow_eq_one_iff
import Theorems.hex_6b.hex_62.Thm_GlobalTheory_nonempty_level_prime_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaDetCompare
open GlobalTheory.IndefiniteRowSideFullHecke
open ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)} {M : ℕ} {y : Fin (2 * P.g) → (baseOver (Sp K) ⟶ P.A)}
  {O : Type} [Ring O]
variable [IsAlgClosed K]
namespace GlobalTheory.ThetaDetCompare
theorem _root_.solution (hL : Laws) (P : PolAV (Sp K)) {l : ℕ} (hl : l.Prime) (hK : (l : K) ≠ 0) (r : ℕ) :
    ∃ y, Frame P (l ^ r) y := by
  have : NeZero (l ^ r) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have : NeZero ((l ^ r : ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (l ^ r)
  have h := hζ.map_of_injective (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.injective
  obtain ⟨lev⟩ := nonempty_level_prime_pow hL K P l r hl hK _ (h.isUnit_unit (NeZero.ne _))
  refine ⟨lev.pt, lev.torsion, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := (pow_eq_one_iff (Nat.mul_one _).symm lev rfl z).1 hz
  exact ⟨_, (pow_one _).symm.trans ha⟩
end GlobalTheory.ThetaDetCompare
