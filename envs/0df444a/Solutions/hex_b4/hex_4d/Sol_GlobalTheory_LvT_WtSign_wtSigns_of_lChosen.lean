-- Prove2me | solution 1 for GlobalTheory.LvT.WtSign.wtSigns_of_lChosen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:37.656802+00:00
-- url     : https://prove2.me/submissions/90441460-d1d9-47ae-8f9d-8eb1d8fe5675

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_LvT_WtSign_mem_tops
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_LvT_WtSign_signLaw_of_inAt
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_LvT_WtSign_wtSigns_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
namespace GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
theorem b'_pos (s : Scale) : 0 < s.b' := by
  have := s.one_lt_alt
  unfold Scale.b' Scale.a Scale.b Scale.X'
  positivity
end GlobalTheory.LvT.WtSign
end
end
section
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
namespace GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
section Chosen
open GlobalTheory.Mem.Num
theorem wtSigns_of_dChosen {C : Formalism.MainNotions.Inhab.FC} {s : Scale} {a b : D.R.A → ℤ} (h : DChosen C s D a b)
    (X : Ch D u) : TwColumn.WtSigns X := by
  have hb : ∀ t ∈ D.host.TT, 0 ≤ b t := fun t ht => by
    have h1 := (b'_pos s).le.trans (h.wt t ht).2.1
    exact_mod_cast h1
  have h1 := signLaw_of_inAt C s D.host a b (Formalism.MainNotions.wordBits D D.u₀) hb (fun τ => (D.eTau τ : D.R.GG)) D.hc
    fun τ => by rw [← D.hcW_base]; exact h.hc D.u₀ τ
  exact (wtSigns_iff X).2 ⟨fun τ hτ => h1.1 τ ((mem_tops τ).1 hτ), h1.2⟩
end Chosen
end GlobalTheory.LvT.WtSign
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
open GlobalTheory.Mem.Num
theorem solution {C : Formalism.MainNotions.Inhab.FC} {L : SizeData₂ D} (h : LChosen C L) (X : Ch D u) : TwColumn.WtSigns X := by
  exact wtSigns_of_dChosen h.d X
