-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.Mod.haar_eq_one_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:19.731862+00:00
-- url     : https://prove2.me/submissions/b9e6ba90-5e8d-4337-9a23-c42e2c2e6f46

import Definitions.hex_34.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_7f.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_HaarEqOneOfSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Mod
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil.Orb.BModbound
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Orb.Mod
theorem _root_.solution (u : kˣ) (hu : u ^ 2 = 1) : MeasureTheory.distribHaarChar k u = 1 := by
  have h := congrArg (MeasureTheory.distribHaarChar k) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h
end PositivityTheory.RgUd.TP.Nil.Orb.Mod
