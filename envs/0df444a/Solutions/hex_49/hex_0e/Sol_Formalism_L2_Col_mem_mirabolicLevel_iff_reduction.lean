-- Prove2me | solution 1 for Formalism.L2.Col.mem_mirabolicLevel_iff_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:49.813124+00:00
-- url     : https://prove2.me/submissions/38d34a2b-ece7-4386-8850-4aa5c8dec832

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Col_rll_mem_mirAt
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} :
    x ∈ J0 hc n ST ↔ x ∈ UAd hc n ∧ ∃ h : x ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)),
      ∀ P ∈ ST, redAt 1 P ⟨x, h⟩ ∈ mirab (kP P) n := by
  constructor
  · intro hx
    refine ⟨hx.1.1, hx.1.2, fun P hP => ?_⟩
    have h1 : x ∈ mirAt (F := F) n P := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx.2 P) hP
    exact ((rll_mem_mirAt n).1 h1).2
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, Subgroup.mem_iInf.2 fun P => Subgroup.mem_iInf.2 fun hP => (rll_mem_mirAt n).2 ⟨h2, h3 P hP⟩⟩
end Formalism.L2.Col
