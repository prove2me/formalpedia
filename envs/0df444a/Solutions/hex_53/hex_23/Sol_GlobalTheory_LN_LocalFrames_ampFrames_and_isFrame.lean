-- Prove2me | solution 1 for GlobalTheory.LN.LocalFrames.ampFrames_and_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:10.479254+00:00
-- url     : https://prove2.me/submissions/329e28b4-29d1-41a7-aece-68334e233806

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmplifyingFrames
import Theorems.hex_2b.hex_4a.Thm_GlobalTheory_LN_LocalFrames_exists_isFrame
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_LN_Frames_exists_isFrame
import Theorems.hex_f5.hex_9d.Thm_GlobalTheory_LN_PolFrames_exists_ampFrames_local
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_LN_PolFrames_exists_local_basisAlong
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.LocalFrames
open GlobalTheory.FrameGen
variable {Z : Scheme.{0}} {G : Over Z} {L : LB G.left} {N : ℕ}
namespace GlobalTheory.LN.LocalFrames
theorem _root_.solution : Laws → Laws2 → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (P : PolAV (Sp R)) (N : ℕ), 1 ≤ N →
    Nonempty (AmpFrames P.A P.L N) ∧ ∃ (n : ℕ) (f : Fin n → _), IsFrame P.A P.L N (jK R) f := by
  intro hL _ R _ _ _ _ P N hN
  refine ⟨⟨(PolFrames.exists_ampFrames_local N hL.secBaseChange R P hN).choose⟩, N ^ P.g, ?_⟩
  obtain ⟨U, hU, b, hb⟩ := PolFrames.exists_local_basisAlong N hL.secBaseChange P hN (IsLocalRing.closedPoint R)
  obtain rfl : U = ⊤ := DVR.eq_top_of_closedPoint_mem U hU
  exact exists_isFrame P.isLB b hb (jK R)
end GlobalTheory.LN.LocalFrames
