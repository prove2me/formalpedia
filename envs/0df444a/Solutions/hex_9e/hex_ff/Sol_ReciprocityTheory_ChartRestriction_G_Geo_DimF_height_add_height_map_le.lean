-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.height_add_height_map_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:08:23.074532+00:00
-- url     : https://prove2.me/submissions/709ff02c-4281-45a3-a742-1c524b6cd50d

import Mathlib
import Definitions.hex_bb.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAA
import Theorems.hex_30.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_isPrime_map_mk
import Theorems.hex_31.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_comap_map_mk
import Theorems.hex_e4.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_finiteHeight_of_dim_lt_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.DimF
variable {A : Type*} [CommRing A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.DimF
theorem _root_.solution [IsNoetherianRing A] [FiniteRingKrullDim A] {q M : Ideal A}
    [q.IsPrime] [M.IsPrime] (h : q ≤ M) :
    q.height + (M.map (Ideal.Quotient.mk q)).height ≤ M.height := by
  have : (M.map (Ideal.Quotient.mk q)).IsPrime := isPrime_map_mk h
  have : (M.map (Ideal.Quotient.mk q)).FiniteHeight :=
    finiteHeight_of_dim_lt_top _ Ideal.IsPrime.ne_top'
      (lt_of_le_of_lt (ringKrullDim_quotient_le q) ringKrullDim_lt_top)
  obtain ⟨lp, hlp, hlenp⟩ := q.exists_ltSeries_length_eq_height
  obtain ⟨lq, hlq, hlenq⟩ := (M.map (Ideal.Quotient.mk q)).exists_ltSeries_length_eq_height
  let l' : LTSeries (PrimeSpectrum A) :=
    lq.map (PrimeSpectrum.comap (Ideal.Quotient.mk q))
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hlast : l'.last = ⟨M, ‹_›⟩ := by
    ext1
    simp only [l', LTSeries.last_map, hlq, PrimeSpectrum.comap_asIdeal]
    exact comap_map_mk h
  have hle : lp.last ≤ l'.head := by
    rw [hlp, ← PrimeSpectrum.asIdeal_le_asIdeal]
    simp only [l', LTSeries.head_map, PrimeSpectrum.comap_asIdeal]
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  rw [← hlenp, ← hlenq, ← Nat.cast_add, (⟨M, ‹_›⟩ : PrimeSpectrum A).height_eq_orderHeight]
  rcases eq_or_lt_of_le hle with e | lt
  · calc ((lp.length + lq.length : ℕ) : ℕ∞) = ((lp.smash l' e).length : ℕ∞) := by simp [l']
      _ ≤ _ := Order.length_le_height (by simp [hlast])
  · calc ((lp.length + lq.length : ℕ) : ℕ∞) ≤ ((lp.append l' lt).length : ℕ∞) := by
          simp [l']
      _ ≤ _ := Order.length_le_height (by simp [hlast])
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
