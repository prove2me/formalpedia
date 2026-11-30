-- Prove2me | solution 1 for Scott1980.Neighborhood.unionMap_rel_Ypd_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:55.345005+00:00
-- url     : https://prove2.me/submissions/5f9544ca-686c-4f08-b757-0dcb974a2dec

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {V : NeighborhoodSystem α} (P : ComputablePresentation V)
    (Q : ComputablePresentation V.PowerDomain) (hQ : ∀ c, Q.X c = V.Ypd P c) {n m : ℕ} :
    (unionMap V).rel (V.PowerDomain.Ypd Q n) (V.Ypd P m)
      ↔ ∀ c ∈ decodeList n, ∀ a ∈ decodeList c, ∃ b ∈ decodeList m, P.X a ⊆ P.X b := by
  constructor
  · rintro ⟨-, -, hbody⟩ c hc a ha
    have hSmem : Q.X c ∈ V.PowerDomain.Ypd Q n :=
      (V.PowerDomain.mem_Ypd Q).mpr ⟨c, hc, Q.mem_X c, subset_rfl⟩
    have hXinS : P.X a ∈ Q.X c := by
      rw [hQ c]; exact (V.mem_Ypd P).mpr ⟨a, ha, P.mem_X a, subset_rfl⟩
    obtain ⟨Y, hYB, hXY⟩ := hbody (Q.X c) hSmem (P.X a) hXinS
    obtain ⟨b, hb, hYin⟩ := (V.mem_Ypd P).mp hYB
    exact ⟨b, hb, hXY.trans hYin.2⟩
  · intro hgen
    refine ⟨V.PowerDomain.Ypd_isPDmem Q n, V.Ypd_isPDmem P m, ?_⟩
    intro S hS X hX
    obtain ⟨c, hc, hScod⟩ := (V.PowerDomain.mem_Ypd Q).mp hS
    have hXinQ : X ∈ Q.X c := hScod.2 hX
    rw [hQ c] at hXinQ
    obtain ⟨a, ha, hXin⟩ := (V.mem_Ypd P).mp hXinQ
    obtain ⟨b, hb, hab⟩ := hgen c hc a ha
    exact ⟨P.X b, (V.mem_Ypd P).mpr ⟨b, hb, P.mem_X b, subset_rfl⟩, hXin.2.trans hab⟩
end Scott1980.Neighborhood
