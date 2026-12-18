-- Prove2me | solution 1 for GlobalTheory.HTGlueLie.ext_coords_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:51:38.470494+00:00
-- url     : https://prove2.me/submissions/9cecaf78-36ec-4cd4-9d1d-8050982b6aad

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFilHtObject
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationOrderStable
import Definitions.hex_0b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedPullConstMorVPull
import Definitions.hex_d0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberHodgeSummandEqGraphCoordinates
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_90.hex_64.Thm_GlobalTheory_HTGlueLie_ext_coords
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.HTGlueLie
variable {k : Type} [Field k] {A₀ : Over (Sp k)} [GrpObj A₀]
namespace GlobalTheory.HTGlueLie
theorem _root_.solution (hA : IsAbelianScheme A₀) {e e' : Crys (divided₂ (GlobalTheory.FODef.sqZero k k)) (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) A₀}
    (h1 : fstC A₀ e = fstC A₀ e') (h2 : (sndC A₀ e : HdR A₀) = sndC A₀ e') : e = e' :=
  ext_coords hA h1 h2
end GlobalTheory.HTGlueLie
