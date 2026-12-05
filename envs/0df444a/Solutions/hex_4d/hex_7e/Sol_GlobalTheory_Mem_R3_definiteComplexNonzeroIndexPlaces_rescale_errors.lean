-- Prove2me | solution 1 for GlobalTheory.Mem.R3.definiteComplexNonzeroIndexPlaces_rescale_errors
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:32.312357+00:00
-- url     : https://prove2.me/submissions/1b947791-dba1-4bc5-9b3c-7893915c4b30

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InGeoIff
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InclUInjective
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DefiniteSideNonzeroIndexPlacesAnyColumnsScale
import Theorems.hex_2f.hex_9c.Thm_GlobalTheory_Mem_R3_cx_Iw_scal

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem solution {Bs : DefBase K} {A : DefAmb Bs} (Y : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (κ lam e)
    (N : IndefNum Bs) (w : HeightOneSpectrum (𝓞 K)) : (reErr (reScal Y κ lam) e).W1 cr N w ↔ Y.W1 cr N w := by
  exact exists_congr fun j => or_congr (not_congr (Eq.congr_left (cx_Iw_scal Y cr κ lam e false j _ _)))
    (or_congr (not_congr (Eq.congr_left (cx_Iw_scal Y cr κ lam e false j _ _))) Iff.rfl)
