-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_mem_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:29:15.879133+00:00
-- url     : https://prove2.me/submissions/3dc27e2a-f8b3-402d-9429-124a7bf24be1

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {O : Type} [CommRing O] (p : ℕ) [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
theorem _root_.solution (m : ℕ) (a b : O)
    (h : Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + 1)}) a = Ideal.Quotient.mk _ b) :
    a ≡ b [SMOD (Ideal.span {(p : O)} ^ m • ⊤ : Submodule O O)] := by
  rw [SModEq.sub_mem]
  have h1 : a - b ∈ Ideal.span {(p : O) ^ (m + 1)} := Ideal.Quotient.eq.mp h
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ m)) h1
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
