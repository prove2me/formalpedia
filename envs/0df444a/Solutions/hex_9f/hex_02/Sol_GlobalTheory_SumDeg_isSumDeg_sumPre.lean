-- Prove2me | solution 1 for GlobalTheory.SumDeg.isSumDeg_sumPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:29:51.385772+00:00
-- url     : https://prove2.me/submissions/09403c4c-6c82-44b2-a4c7-4696910ccfd4

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_SumDeg_mapsAt_extAt
import Theorems.hex_81.hex_61.Thm_GlobalTheory_CubeExtension_eSec_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_98.hex_97.Thm_GlobalTheory_PolExtend_eSec_comp
import Theorems.hex_35.hex_64.Thm_GlobalTheory_PolProd_eSec_comp
import Theorems.hex_b1.hex_9c.Thm_GlobalTheory_RigidLocal_eSec_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_8f.hex_d9.Thm_GlobalTheory_ToSplit_eSec_comp
import Theorems.hex_0d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_idIsoL_isGen
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]
variable [IsIso (lift a₁ a₂)]
variable (h : P.L = sL D₁ D₂ P a₁ a₂)
namespace GlobalTheory.SumDeg
theorem _root_.solution : IsSumDeg (sumPre D₁ D₂ P a₁ a₂ h) D₁ D₂ a₁ a₂ (AddMonoidHom.fst D₁.X D₂.X)
    (AddMonoidHom.snd D₁.X D₂.X) where
  hom₁ := inferInstanceAs (IsMonHom a₁)
  hom₂ := inferInstanceAs (IsMonHom a₂)
  lim := inferInstanceAs (IsIso (lift a₁ a₂))
  xsum := Function.bijective_id
  c_pr₁ := fun _ => pairPt_fst a₁ a₂ _ _
  c_pr₂ := fun _ => pairPt_snd a₁ a₂ _ _
  w := ⟨CubePf.idIsoL (sL D₁ D₂ P a₁ a₂), CubePf.idIsoL_isGen (withL P _ h).isLB,
    mapsAt_extAt D₁.P.L D₂.P.L a₁.left a₂.left (eSec P.A) 1 _ (eSec_comp a₁) D₁.rig _ (eSec_comp a₂) D₂.rig
      D₁.rig_gen D₂.rig_gen,
    fun x => mapsAt_extAt D₁.P.L D₂.P.L a₁.left a₂.left _ (-1) _ (ptK_fst D₁ D₂ P a₁ a₂ x) (D₁.psi x.1)
      _ (ptK_snd D₁ D₂ P a₁ a₂ x) (D₂.psi x.2) (D₁.psi_gen x.1) (D₂.psi_gen x.2)⟩
end GlobalTheory.SumDeg
