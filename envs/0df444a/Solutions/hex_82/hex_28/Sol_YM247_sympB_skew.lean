-- Prove2me | solution 1 for YM247.sympB_skew
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:20:41.748164+00:00
-- url     : https://prove2.me/submissions/6c7edece-9cc9-45ed-a5ed-df295c8ee456

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (u v : Vec4) :
    sympB u v + sympB v u = 0 ∧ sympB u u = 0 := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  dsimp [sympB]
  have c1 : u0 * v1 = v1 * u0 := Int.mul_comm u0 v1
  have c2 : u1 * v0 = v0 * u1 := Int.mul_comm u1 v0
  have c3 : u2 * v3 = v3 * u2 := Int.mul_comm u2 v3
  have c4 : u3 * v2 = v2 * u3 := Int.mul_comm u3 v2
  have d1 : u0 * u1 = u1 * u0 := Int.mul_comm u0 u1
  have d2 : u2 * u3 = u3 * u2 := Int.mul_comm u2 u3
  exact ⟨by omega, by omega⟩
