-- Prove2me | solution 1 for GlobalTheory.K5.GeoKummer.d_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:54.277275+00:00
-- url     : https://prove2.me/submissions/d0e1960b-56a8-4ab6-8b35-96b773f54170

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDRootTwist
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndepStatement
import Definitions.hex_3b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEqStatement
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmul
import Theorems.hex_7c.hex_d2.Thm_GlobalTheory_T_smul_kaehlerD_reparametrization_eq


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
theorem _root_.solution {T : Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω} (hψ : IsReb T L ψ) (b : Lau p)
    (x y qL : integralClosure (O0 p) Ω) (hx : (x : Ω) = ψ (algebraMap (Lau p) (O0 p) b))
    (hy : (y : Ω) = ψ (algebraMap (Lau p) (O0 p) (thL b))) (hq : (qL : Ω) = T.qq L) :
    qL • KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) x =
      y • KaehlerDifferential.D (O0 p) (integralClosure (O0 p) Ω) qL :=
  GlobalTheory.T.smul_kaehlerD_reparametrization_eq p Ω T L ψ hψ b x y qL hx hy hq
end GlobalTheory.K5.GeoKummer
