-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.coe_inv_eq_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:48:43.595343+00:00
-- url     : https://prove2.me/submissions/2e0b9996-4ae0-418e-a3e2-96ed831448a8

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ} {m : ℕ} (hm : (m : ℚ_[p]) ≠ 0)
    (h : ((u : ℤ_[p]) : ℚ_[p]) = (m : ℚ_[p])⁻¹) : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = m := by
  have e : (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((u : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  rw [h] at e
  apply Subtype.ext
  rw [PadicInt.coe_natCast]
  exact (mul_inv_eq_one₀ hm).1 e
end GroundTheory.Global.DirichletHecke
