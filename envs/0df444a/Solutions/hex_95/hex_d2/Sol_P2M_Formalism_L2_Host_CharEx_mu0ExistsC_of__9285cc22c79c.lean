-- Prove2me | solution 1 for P2M_Formalism_L2_Host_CharEx_mu0ExistsC_of__9285cc22c79c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:19.701494+00:00
-- url     : https://prove2.me/submissions/4f3e69d2-0835-4c84-8071-9f02d1bde752

import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_db.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdeleUnitsOpen
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Theorems.hex_d6.hex_84.Thm_Formalism_L2_Host_CharEx_mu0ExistsC_of
import Theorems.hex_d0.hex_b2.Thm_IdeleUnitsOpen
import Theorems.hex_ff.hex_d4.Thm_PI_IdeleUnitsOpenW_openUnits
import Theorems.hex_54.hex_f3.Thm_PI_character_extension_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
open Formalism.L2.Col
variable {X : Fields} (σ₀ : X.K →+* ℂ)
namespace Formalism.L2.Host.CharEx
theorem _root_.solution {Pr : Primes X} {m : ℕ} {Ch : Chars X Pr m} {e : X.Tau → ℚ} {j : Fin m} {Φ : Ideles X.E →* ℂˣ}
    (hq : MuZeroQuasiCharacterCondition σ₀ Ch e j Φ) : ∃ χ : HChar X.E, Col.IsMu0 Ch σ₀ e j χ :=
  mu0ExistsC_of σ₀ PI.character_extension_exists (PI.IdeleUnitsOpenW.openUnits X.E) hq
end Formalism.L2.Host.CharEx
