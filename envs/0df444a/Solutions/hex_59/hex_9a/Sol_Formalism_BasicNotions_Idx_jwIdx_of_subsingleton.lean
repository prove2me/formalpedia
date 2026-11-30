-- Prove2me | solution 1 for Formalism.BasicNotions.Idx.jwIdx_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:36:22.339807+00:00
-- url     : https://prove2.me/submissions/441e84ac-ffaf-434e-8280-071b5e8e94ed

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.BasicNotions.Idx
theorem _root_.solution (D : D7) (μ : D.what₂.Tup) (j : ℕ) (w : D.what₂.places.Pl)
    [Subsingleton (D.what₂.MtL μ j)] : jwIdx D μ j w = 0 := by
  have h : TjL D μ j = TjDual D μ j := SetLike.ext fun x => by
    rw [Subsingleton.elim x 0]; exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  unfold jwIdx Formalism.HermitianLatticesTheory.lidx
  rw [← h]; exact sub_self _
end Formalism.BasicNotions.Idx
