-- Prove2me | solution 1 for GlobalTheory.IsoValConst.stalk_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:06.534781+00:00
-- url     : https://prove2.me/submissions/4958bf22-20d1-47cd-8326-2182b3caf4fb

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_2b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoValuesConstantOfSameCubeTheta
import Theorems.hex_32.hex_0f.Thm_GlobalTheory_IsoValConst_const_vF
import Theorems.hex_1d.hex_2f.Thm_GlobalTheory_IsoValConst_const_sF
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.IsoValConst
open GlobalTheory.TorusExt GlobalTheory.ArcTransport
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (z : Sp F)
namespace GlobalTheory.IsoValConst
theorem _root_.solution : ∃ ρ : ((Sp F).presheaf.stalk z)ˣ, ∀ x : N.A,
    stalkConst z (N.th x) * ρ.val = sval (Z := Sp F) ν.th (ν.eA x).left z ν.J :=
  ⟨_, fun x => (congrArg _ (const_vF _ _ (good ν z)).symm).trans ((map_mul _ _ _).symm.trans
    ((congrArg (stalkConst z) (ν.th_eq x)).trans (const_sF _ _ (good ν z))))⟩
end GlobalTheory.IsoValConst
