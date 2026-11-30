-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.integral_ideal_norm_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:44:03.214347+00:00
-- url     : https://prove2.me/submissions/20195f75-b88e-4424-a792-32a2d1157575

import Definitions.hex_16.hex_83.Def_RLT136_LibC

namespace RamanujanLiftTower136.Tower.NI136
open RamanujanLiftTower136.Tower

theorem order_integral {B : Set D} (hB : isOrder B) {x : D} (hx : x ∈ B) :
    (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x) := by
  obtain ⟨⟨L, hL, hfg, -⟩, hone, hmul⟩ := hB
  have hLne : L ≠ ⊥ := by
    intro h; have : (1 : D) ∈ L := by rw [← SetLike.mem_coe, hL]; exact hone
    rw [h, Submodule.mem_bot] at this; exact one_ne_zero this
  apply trd_nrd_integral _ (isIntegral_of_stable L hfg hLne _ ?_)
  intro y hy
  rw [← SetLike.mem_coe, hL] at hy ⊢; exact hmul _ hx _ hy

theorem norm_integral {B I : Set D} (hB : isOrder B) (hI : I ⊆ B) :
    idealNorm I ≤ idealAsModule ⊤ := by
  unfold idealNorm idealAsModule
  rw [Submodule.span_le]
  rintro c ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := (order_integral hB (hI hx)).2
  apply Submodule.subset_span
  exact ⟨n, trivial, hn⟩

end RamanujanLiftTower136.Tower.NI136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ B : Set D, isOrder B → ∀ x ∈ B,
      (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x)) ∧
    (∀ B I : Set D, isOrder B → I ⊆ B → idealNorm I ≤ idealAsModule ⊤) :=
  ⟨fun B hB x hx => RamanujanLiftTower136.Tower.NI136.order_integral hB hx,
    fun B I hB hI => RamanujanLiftTower136.Tower.NI136.norm_integral hB hI⟩
