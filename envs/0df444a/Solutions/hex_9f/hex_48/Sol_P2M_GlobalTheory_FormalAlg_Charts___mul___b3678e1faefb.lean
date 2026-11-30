-- Prove2me | solution 1 for P2M_GlobalTheory_FormalAlg_Charts___mul___b3678e1faefb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:22:45.115651+00:00
-- url     : https://prove2.me/submissions/d3e18cfe-8686-408b-bbb1-07c1e531fbf9

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Theorems.hex_56.hex_c5.Thm_GlobalTheory_SmallExtLift_Rel_cocycle
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.FormalAlg
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
  {β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left} {n : ℕ}
namespace GlobalTheory.FormalAlg
namespace Charts
theorem _root_.solution (C : Charts I Y β n) (i j : Fin (n + 1)) :
    rs (Y 0).left (inf_le_left : C.D 0 i ⊓ C.D 0 j ≤ C.D 0 i) (C.ρ 0 i j) *
      rs (Y 0).left (inf_le_right : C.D 0 i ⊓ C.D 0 j ≤ C.D 0 j) (C.ρ 0 j i) = 1 := by

  have h := C.cocycle i j i
  rw [C.ρ_self, map_one] at h
  exact h.symm
end Charts
end GlobalTheory.FormalAlg
