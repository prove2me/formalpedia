-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.seen_le_L0X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:41:21.501628+00:00
-- url     : https://prove2.me/submissions/3dc1e024-1939-4ef6-96d9-0d107ea0d444

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_LoopC_Partner_mem_seen
import Theorems.hex_ed.hex_fe.Thm_Formalism_MainNotions_X_le_orth_Xplus
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : LatV D}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {T : D.host.E} (F : Fg D T) (H : Submodule D.host.E (hS D).V) (hH : H ≤ orth (hS D) (Xplus F)) :
    seen D F (Λ ⊓ toO (hS D) H) ≤ L0X D Λ F := by
  intro w hw
  obtain ⟨y, hy, e⟩ := (mem_seen F _ w).1 hw
  have h1 := (mem_orth_iff _ _).1 (hH hy.2)
  have h2 : D.sp.iXY 0 w ∈ orth (hS D) (Xplus F) := by
    have := Submodule.add_mem _ (hH hy.2) (X_le_orth_Xplus F.fl e)
    rwa [add_sub_cancel] at this
  rw [mem_orth_iff] at h2
  exact ⟨⟨Submodule.mem_sup.2 ⟨y, ⟨hy.1, (mem_orth_iff _ _).2 fun x hx => h1 x (Submodule.mem_sup_left hx)⟩, _, e,
    add_sub_cancel _ _⟩, (mem_orth_iff _ _).2 fun x hx => h2 x (Submodule.mem_sup_left hx)⟩,
    h2 _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
end GlobalTheory.LoopC.Partner
