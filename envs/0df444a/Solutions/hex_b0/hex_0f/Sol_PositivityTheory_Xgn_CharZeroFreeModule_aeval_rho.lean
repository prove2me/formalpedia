-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.aeval_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:01:37.104391+00:00
-- url     : https://prove2.me/submissions/ebdf84dd-3a6b-48a1-93c0-157390ec1c63

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution {R k W : Type} [CommRing R] [Field k] [AddCommGroup W] [Module k W]
    (ρ : R →+* Module.End k W) (a : R) (P : ℤ[X]) :
    aeval (ρ a) (P.map (Int.castRingHom k)) = ρ (aeval a P) := by
  have h := Polynomial.aeval_algHom_apply ρ.toIntAlgHom a P
  have h2 := Polynomial.aeval_map_algebraMap k (ρ a) P
  exact h2.trans h
end PositivityTheory.Xgn.CharZeroFreeModule
