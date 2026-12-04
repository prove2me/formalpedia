-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Dat.levOf_resR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:32.25611+00:00
-- url     : https://prove2.me/submissions/118385a0-f18e-4920-8511-efe907d98d82

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoIff
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InclUInjective
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DefiniteSideNonzeroIndexPlacesAnyColumnsScale
import Theorems.hex_c7.hex_5a.Thm_GlobalTheory_Mem_R3_Res_levCh_is
import Theorems.hex_c9.hex_c2.Thm_GlobalTheory_Mem_R3_inclU_injective
import Theorems.hex_31.hex_70.Thm_GlobalTheory_Mem_R3_usedOf_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
  {Wt Wt' : Set X.B.places.Pl} (z : Dat X I hX T Wt)
open GlobalTheory.Mem.R3.Dat
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.R3.Dat
theorem _root_.solution (h : Wt' ⊆ Wt) : LevOf X I (usedOf I T Wt') (z.resR h).toLevCh where
  is := Res.levCh_is (L := z.R.toLevCh) (inclU_injective (usedOf_mono I T h)) z.lev.is
  C := z.lev.C
  xiH t := z.lev.xiH (inclU I (usedOf_mono I T h) t)
  Pg := z.lev.Pg
  Q t := z.lev.Q (inclU I (usedOf_mono I T h) t)
  beta := z.lev.beta
end GlobalTheory.Mem.R3.Dat
