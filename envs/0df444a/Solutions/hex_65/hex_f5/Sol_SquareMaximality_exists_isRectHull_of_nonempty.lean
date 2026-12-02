-- Prove2me | solution 1 for SquareMaximality.exists_isRectHull_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:48.791134+00:00
-- url     : https://prove2.me/submissions/bfa20970-aad7-4848-9e9c-f2376861248c

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
attribute [local simp] SquareMaximality.rectangle_card



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (S : Finset Point) (hS : S.Nonempty) :
    ∃ a b : ℤ, ∃ r s : ℕ, IsRectHull S a b r s := by
  let xs : Finset ℤ := S.image Prod.fst
  let ys : Finset ℤ := S.image Prod.snd

  obtain ⟨p₀, hp₀⟩ := hS
  have hxs : xs.Nonempty := by
    exact ⟨p₀.1, Finset.mem_image_of_mem Prod.fst hp₀⟩
  have hys : ys.Nonempty := by
    exact ⟨p₀.2, Finset.mem_image_of_mem Prod.snd hp₀⟩

  let a : ℤ := xs.min' hxs
  let c : ℤ := xs.max' hxs
  let b : ℤ := ys.min' hys
  let d : ℤ := ys.max' hys
  let r : ℕ := (c - a).toNat + 1
  let s : ℕ := (d - b).toNat + 1

  have hac : a ≤ c := by
    exact Finset.min'_le xs c (Finset.max'_mem xs hxs)
  have hbd : b ≤ d := by
    exact Finset.min'_le ys d (Finset.max'_mem ys hys)
  have hr_cast : ((c - a).toNat : ℤ) = c - a := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hac)
  have hs_cast : ((d - b).toNat : ℤ) = d - b := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hbd)

  have hleft : ∃ p ∈ S, p.1 = a := by
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (Finset.min'_mem xs hxs)
    exact ⟨p, hp, hpa⟩
  have hright : ∃ p ∈ S, p.1 = a + r - 1 := by
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp (Finset.max'_mem xs hxs)
    refine ⟨p, hp, ?_⟩
    change p.1 = c at hpc
    dsimp [r]
    rw [hr_cast]
    omega
  have hbottom : ∃ p ∈ S, p.2 = b := by
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys)
    exact ⟨p, hp, hpb⟩
  have htop : ∃ p ∈ S, p.2 = b + s - 1 := by
    obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp (Finset.max'_mem ys hys)
    refine ⟨p, hp, ?_⟩
    change p.2 = d at hpd
    dsimp [s]
    rw [hs_cast]
    omega

  refine ⟨a, b, r, s, ?_⟩
  refine ⟨by simp [r], by simp [s], ?_, hleft, hright, hbottom, htop⟩
  intro p hp
  have hpx : p.1 ∈ xs := Finset.mem_image_of_mem Prod.fst hp
  have hpy : p.2 ∈ ys := Finset.mem_image_of_mem Prod.snd hp
  have hax : a ≤ p.1 := Finset.min'_le xs p.1 hpx
  have hxc : p.1 ≤ c := Finset.le_max' xs p.1 hpx
  have hby : b ≤ p.2 := Finset.min'_le ys p.2 hpy
  have hyd : p.2 ≤ d := Finset.le_max' ys p.2 hpy
  rcases p with ⟨x, y⟩
  rw [rectangle]
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · rw [Finset.mem_Ico]
    constructor
    · exact hax
    · change x < a + (r : ℤ)
      dsimp [r]
      rw [hr_cast]
      omega
  · rw [Finset.mem_Ico]
    constructor
    · exact hby
    · change y < b + (s : ℤ)
      dsimp [s]
      rw [hs_cast]
      omega
end SquareMaximality
