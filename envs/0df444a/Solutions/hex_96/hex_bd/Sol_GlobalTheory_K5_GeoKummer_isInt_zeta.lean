-- Prove2me | solution 1 for GlobalTheory.K5.GeoKummer.isInt_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:56.035152+00:00
-- url     : https://prove2.me/submissions/51b14d88-2cdf-4c69-adaa-27d5c7a575a4

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDRootTwist
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndepStatement
import Definitions.hex_3b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEqStatement
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoKummer
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.GeoKummer
theorem _root_.solution (T : Tower p Ω) (m : ℕ) : IsIntegral (O0 p) (T.ζ m) :=
  IsIntegral.of_pow (pow_pos hp.out.pos m) (by rw [(T.prim m).pow_eq_one]; exact isIntegral_one)
end GlobalTheory.K5.GeoKummer
