-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.til_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:06:19.072634+00:00
-- url     : https://prove2.me/submissions/996bc774-4c8a-4a14-9a57-94134ef1a557

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val
import Theorems.hex_de.hex_df.Thm_Formalism_L2_Col_Deco_til_act
import Theorems.hex_bd.hex_27.Thm_Formalism_L2_Col_DecoSet_smul_val
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (a : UF E n × GLG E n SG) (d : DecoSet E n ∅ SG) {pi : 𝓞 E}
    (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal) :
    DecoSet.til (ST := ST) pi (a • d) = (extU a.1, extG a.2) • DecoSet.til (ST := ST) pi d := by
  apply Subtype.ext
  rw [DecoSet.smul_val, DecoSet.til_val (a • d) hT hG, DecoSet.til_val d hT hG, DecoSet.smul_val,
    Deco.til_act]
  rfl
end DecoSet
end Formalism.L2.Col
