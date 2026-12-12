-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu.mulO_apply
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T22:48:25.958014+00:00
-- url     : https://prove2.me/submissions/8a12f1c8-6aae-4f32-a8bf-ed95c38b24b4

import Definitions.hex_3a.hex_40.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JArith

open Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.Ker Formalism.L2.Ker.Cd

theorem solution {D : Car} {N N' : ℕ} (r : D.host.E) (x : TaylorLogMetric.VC D N N')
    (τ : D.what₂.Tau) (i : Fin N') (j : Fin N) :
    J.mulO N N' r x τ i j = TaylorLogMetric.embT D τ r * x τ i j := by
  rfl
