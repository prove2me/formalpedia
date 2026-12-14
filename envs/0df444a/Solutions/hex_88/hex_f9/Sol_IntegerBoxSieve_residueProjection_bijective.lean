-- Prove2me | solution 1 for IntegerBoxSieve.residueProjection_bijective
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:55:35.061508+00:00
-- url     : https://prove2.me/submissions/2b06fe2d-b6ca-4cf1-84f9-923639f43c5d

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false


section



namespace IntegerBoxSieve





















/-- The residue projections for pairwise coprime moduli give the Chinese
remainder bijection. -/
theorem _root_.solution {ι : Type*} (P : Finset ι) (m : ι → ℕ)
    (hm : ∀ p ∈ P, m p ≠ 0)
    (hc : Set.Pairwise (↑P : Set ι) fun p q => (m p).Coprime (m q)) :
    Function.Bijective (residueProjection P m) := by
  classical
  letI : NeZero (∏ p ∈ P, m p) := ⟨Finset.prod_ne_zero_iff.mpr hm⟩
  letI (p : P) : NeZero (m p) := ⟨hm p p.property⟩
  have hcard : Fintype.card (ZMod (∏ p ∈ P, m p)) =
      Fintype.card ((p : P) → ZMod (m p)) := by
    simp only [ZMod.card,Fintype.card_pi,Finset.prod_coe_sort]
  have hsurj : Function.Surjective (residueProjection P m) := by
    intro v
    let a (p : ι) := if hp : p ∈ P then (v ⟨p,hp⟩).val else 0
    let b := Nat.chineseRemainderOfFinset a m P hm hc
    refine ⟨(b.val : ZMod (∏ p ∈ P, m p)),?_⟩
    funext p
    change ZMod.castHom (Finset.dvd_prod_of_mem m p.property) _ (b.val : ZMod (∏ p ∈ P, m p)) = v p
    rw [map_natCast,← ZMod.natCast_zmod_val (v p)]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    simpa only [a,dif_pos p.property] using b.property p p.property
  exact ⟨hsurj.injective_of_finite (Fintype.equivOfCardEq hcard),hsurj⟩









end IntegerBoxSieve

end
