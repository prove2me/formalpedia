-- Prove2me | solution 1 for Formalism.L2.Col.HeckePolyFor.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:51:49.175858+00:00
-- url     : https://prove2.me/submissions/497508e8-d4c5-4e76-ab22-f477003d5a6d

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
namespace HeckePolyFor
theorem _root_.solution {op : I → Module.End K V} {p q : K[X]} (h : HeckePolyFor op p) (hq : q ≠ 0) (hpq : p ∣ q) :
    HeckePolyFor op q := by
  obtain ⟨s, hs, hz⟩ := h.2
  obtain ⟨r, rfl⟩ := hpq
  exact ⟨hq, s, hs, fun y hy => by rw [map_mul, hz y hy, zero_mul]⟩
end HeckePolyFor
end Formalism.L2.Col
