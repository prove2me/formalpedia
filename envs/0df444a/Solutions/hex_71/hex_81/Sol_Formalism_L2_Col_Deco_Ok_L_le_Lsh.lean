-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.L_le_Lsh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:03:00.555452+00:00
-- url     : https://prove2.me/submissions/fc71aff9-db1c-4eab-8293-6f7bfe4c63c3

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d8.hex_d7.Thm_Formalism_L2_Col_Deco_Ok_L_le_N
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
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
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) : d.L ≤ d.Lsh := le_trans hd.L_le_N hd.N_le_Lsh
end Deco.Ok
end Formalism.L2.Col
