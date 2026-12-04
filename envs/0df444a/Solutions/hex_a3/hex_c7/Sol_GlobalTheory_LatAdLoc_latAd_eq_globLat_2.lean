-- Prove2me | solution 2 for GlobalTheory.LatAdLoc.latAd_eq_globLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:27.562185+00:00
-- url     : https://prove2.me/submissions/a6d95d10-73ab-4354-bf1f-aa8a462a5024

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatAdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.LatAdLoc
theorem _root_.solution {N : ℕ} (x : GL (Fin N) (E ⊗[F] 𝔸)) (Lb : Submodule (𝓞 E) (Fin N → E)) :
    latAd x Lb = Formalism.UG.CS.globLat x Lb :=
  Submodule.span_eq (Formalism.UG.CS.globLat x Lb)
end GlobalTheory.LatAdLoc
