-- Prove2me | solution 1 for Formalism.L2.Col.host_emb_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:25.333386+00:00
-- url     : https://prove2.me/submissions/785b03ea-b81c-47e4-b0ad-a09e911017c9

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_f5.hex_5f.Thm_Formalism_L2_Col_sQ_mul_cc
import Theorems.hex_83.hex_c1.Thm_Formalism_L2_Col_hemb_val
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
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
theorem _root_.solution (g g' : R.Psi) :
    ¬ ∀ x, tauCo ι hE (embQ H.toHostRaw g) x = tauCo ι hE (embQ H.toHostRaw g') (cLL ι H.EQ x) := by
  intro h
  have hg : (g : R.GG) = (g' : R.GG) * R.cc := by
    apply T.sQ_injective
    ext x
    rw [sQ_mul_cc T ι, ← hemb_val T ι LL hE g x, ← hemb_val T ι LL hE g', h]
  have h1 := (Formalism.HC.Frame.mem_Psi_iff _).1 g.2
  have h2 := (Formalism.HC.Frame.mem_Psi_iff _).1 g'.2
  rw [hg] at h1
  have h3 : (g' : R.GG).1.2 * (-1) = 1 := h1
  rw [h2] at h3
  exact absurd h3 (by decide)
end Formalism.L2.Col
