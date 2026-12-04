-- Prove2me | solution 1 for P2M_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves__e0f2965245da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:18.247361+00:00
-- url     : https://prove2.me/submissions/beff415e-90ed-4496-94ae-4a22ca1ad14d

import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_07.hex_19.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharExtend
import Definitions.hex_db.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdeleUnitsOpen
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Theorems.hex_d8.hex_dc.Thm_Formalism_L2_Host_CharEx_etaTExistsC_of_leaves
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
theorem _root_.solution (hI : InfChar (X.embC σ₀) (fun _ => (1 : ℤ)))
    (hF : EtaFinCheckC X) (hIn : EtaInfCheckC σ₀) (s0 : X.E) (h1 : GlobFormC X s0) (h2 : EtaRecFC σ₀)
    (h3 : EtaSqrtDC σ₀ s0) : ∃ χ : HChar X.E, Col.IsEtaT X σ₀ χ :=
  etaTExistsC_of_leaves σ₀ PI.character_extension_exists (PI.IdeleUnitsOpenW.openUnits X.E) hI hF hIn s0 h1 h2 h3
end Formalism.L2.Host.CharEx
