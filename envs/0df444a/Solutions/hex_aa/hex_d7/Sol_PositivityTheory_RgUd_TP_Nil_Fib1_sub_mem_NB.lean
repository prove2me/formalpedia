-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.sub_mem_NB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:37:30.545232+00:00
-- url     : https://prove2.me/submissions/d5e63905-ff99-4a15-9331-fa4fe7db7c77

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Definitions.hex_33.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ZpartUnique
import Theorems.hex_83.hex_db.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_zpart_spec
import Theorems.hex_e3.hex_5a.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_Z_sub_Bz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (hZ : CR Z) {x : Matrix (Fin n) (Fin n) k}
    (hx : x ∈ CC Z) : x - zpart Z x ∈ NB Z := by
  obtain ⟨h0, hn0⟩ := zpart_spec hx
  refine ⟨fun a ha => ?_, hn0⟩
  rw [mul_sub, sub_mul, hx.2 a ha, Z_sub_Bz hZ h0 a ha]
end PositivityTheory.RgUd.TP.Nil.Fib1
