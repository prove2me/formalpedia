-- Prove2me | solution 1 for GlobalTheory.Poinc.Eq8.isCpl_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:05:21.687397+00:00
-- url     : https://prove2.me/submissions/dbbe7453-59bd-490c-8910-2028c75317fb

import Mathlib
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Eq8
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ}
namespace GlobalTheory.Poinc.Eq8
theorem _root_.solution (O : Type) [CommRing O] [IsLocalRing O] :
    IsCpl (algebraMap O (AdicCompletion (maximalIdeal O) O)) :=
  ⟨RingEquiv.refl _, fun _ => rfl⟩
end GlobalTheory.Poinc.Eq8
