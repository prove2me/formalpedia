-- Prove2me | solution 1 for Formalism.L2.Col.host_emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:21.87158+00:00
-- url     : https://prove2.me/submissions/74d9dcf6-f0b8-4845-9133-95f56e83c832

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_83.hex_c1.Thm_Formalism_L2_Col_hemb_val
import Theorems.hex_6d.hex_9e.Thm_Formalism_L2_Host_Frame_sQ_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
variable (ι : Qb →+* ℂ) (LL : Fld) [Normal ℚ LL] (hE : H.EQ ≤ LL)
include T
namespace Formalism.L2.Col
theorem _root_.solution (g g' : R.Psi)
    (h : ∀ x, tauCo ι hE (embQ H.toHostRaw g) x = tauCo ι hE (embQ H.toHostRaw g') x) : g = g' := by
  apply Subtype.ext
  apply T.sQ_injective
  ext x
  rw [← hemb_val T ι LL hE g x, ← hemb_val T ι LL hE g' x, h]
end Formalism.L2.Col
