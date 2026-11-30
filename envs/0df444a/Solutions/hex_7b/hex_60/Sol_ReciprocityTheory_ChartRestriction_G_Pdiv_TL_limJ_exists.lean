-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:53:46.272205+00:00
-- url     : https://prove2.me/submissions/73a3105b-e26c-4c26-a0ff-80d9e6ad5e5f

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_45.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_mem_smul_top
import Theorems.hex_c9.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_back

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
theorem _root_.solution (x : ∀ n, O ⧸ Ideal.span {(p : O) ^ (n + 1)})
    (hx : ∀ n, redQ p n (x (n + 1)) = x n) :
    ∃ a : O, ∀ n, Ideal.Quotient.mk (Ideal.span {(p : O) ^ (n + 1)}) a = x n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (x n)
  have hdown : ∀ m j, Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + 1)}) (f (m + j)) = x m :=
    fun m j => limJ_back p x hx m j (f (m + j)) (hf (m + j))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : O)}) f (fun {m n} hmn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    apply limJ_mem_smul_top p m
    rw [hf m, hdown m j])
  refine ⟨L, fun n => ?_⟩
  have h1 := hL (n + 1)
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at h1
  rw [← hdown n 1]
  exact (Ideal.Quotient.eq.mpr h1).symm
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
