-- Prove2me | solution 1 for GlobalTheory.KerRangeCount.finrank_comap_mkQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:42.677424+00:00
-- url     : https://prove2.me/submissions/5923a559-0e0d-49b0-a67b-b4ad9f51d1ab

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
namespace GlobalTheory.KerRangeCount
theorem _root_.solution (A : Submodule k V) (W : Submodule k (V ⧸ A)) :
    Module.finrank k (W.comap A.mkQ) = Module.finrank k A + Module.finrank k W := by
  have h1 := (W.comap A.mkQ).finrank_quotient_add_finrank
  have h2 := A.finrank_quotient_add_finrank
  have h3 := W.finrank_quotient_add_finrank
  have hle : A ≤ W.comap A.mkQ := Submodule.le_comap_mkQ A W
  have e : (W.comap A.mkQ).map A.mkQ = W := Submodule.map_comap_eq_of_surjective A.mkQ_surjective W
  have h4 := (Submodule.quotientQuotientEquivQuotient A (W.comap A.mkQ) hle).finrank_eq
  rw [e] at h4
  omega
end GlobalTheory.KerRangeCount
