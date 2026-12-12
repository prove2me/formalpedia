-- Prove2me | solution 1 for GlobalTheory.FamPull.up_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:13.372949+00:00
-- url     : https://prove2.me/submissions/94740ea8-6bea-4313-8632-b4051c613114

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_TorsionFixedAut_sval_add
import Theorems.hex_ee.hex_e2.Thm_GlobalTheory_UU_SecMod_sval_add
import Theorems.hex_08.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open GlobalTheory.ArcPull
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {hD : IsPullDeg φ D D'} {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
omit hκ
namespace GlobalTheory.FamPull
theorem _root_.solution {k : ℕ} {s t : Fam D F k} {s' t' : Fam D' F k}
    (hs : ∀ α β, hD.xe α = β → SecUp hD κ (s'.s α) (s.s β)) (ht : ∀ α β, hD.xe α = β → SecUp hD κ (t'.s α) (t.s β)) :
    ∀ α β, hD.xe α = β → SecUp hD κ ((s' + t').s α) ((s + t).s β) := fun α β e Z r z J J' hJ hJ' => by
  rw [sval_add _ _ _ _ z hJ, sval_add _ _ _ _ z hJ', hs α β e Z r z J J' hJ hJ', ht α β e Z r z J J' hJ hJ', mul_add]
end GlobalTheory.FamPull
