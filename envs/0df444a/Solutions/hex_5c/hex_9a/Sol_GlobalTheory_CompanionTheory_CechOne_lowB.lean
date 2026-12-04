-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechOne.lowB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:51:06.915197+00:00
-- url     : https://prove2.me/submissions/750a053d-a380-4085-a0db-c764061330d0

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_fe.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply
import Theorems.hex_75.hex_59.Thm_GlobalTheory_CompanionTheory_CechOne_d_of_mem_B

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechOne
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R} {E : Cx.{w'} R} (e : DCx.AugRow E K) {a : ℕ}
namespace GlobalTheory.CompanionTheory.CechOne
theorem _root_.solution (hr0 : ∀ q x, K.dh 0 q x = 0 → ∃ y, e.ε q y = x)
    (hr : ∀ p q x, K.dh (p + 1) q x = 0 → ∃ y, K.dh p q y = x)
    (hc : ∀ p q, q ≠ a → ∀ x, K.dv p q x = 0 → x ∈ (K.col p).B q) : ∀ q, q ≤ a → LowB e q := by
  intro q
  induction q with
  | zero =>
    intro _
    constructor
    · intro p b hb _
      have h0 : b = 0 := hb
      exact ⟨0, Submodule.zero_mem _, by rw [h0, map_zero]⟩
    · intro b hb _
      have h0 : b = 0 := hb
      exact ⟨0, Submodule.zero_mem _, by rw [h0, map_zero]⟩
  | succ q ih =>
    intro hq
    obtain ⟨i1, -⟩ := ih (by omega)
    have L1 : ∀ p (x : K.X (p + 1) q), K.dv (p + 1) q x = 0 → K.dh (p + 1) q x = 0 →
        ∃ y, K.dh p q y = x ∧ K.dv p q y = 0 := by
      intro p x hv hh
      obtain ⟨b', hb', e'⟩ := i1 p x (hc _ _ (by omega) x hv) hh
      exact ⟨b', e', d_of_mem_B (K.col p) q b' hb'⟩
    constructor
    · rintro p b ⟨c, rfl⟩ hb
      change K.dh (p + 1) (q + 1) (K.dv (p + 1) q c) = 0 at hb
      rw [K.hv] at hb
      obtain ⟨y, hy, hyv⟩ := L1 (p + 1) (K.dh (p + 1) q c) hb (K.hh _ _ _)
      obtain ⟨v, hv⟩ := hr p q (c - y) (by rw [map_sub, hy, sub_self])
      refine ⟨K.dv p q v, ⟨v, rfl⟩, ?_⟩
      change K.dh p (q + 1) (K.dv p q v) = K.dv (p + 1) q c
      rw [K.hv, hv, map_sub, hyv, sub_zero]
    · rintro b ⟨c, rfl⟩ hb
      change K.dh 0 (q + 1) (K.dv 0 q c) = 0 at hb
      rw [K.hv] at hb
      obtain ⟨y, hy, hyv⟩ := L1 0 (K.dh 0 q c) hb (K.hh _ _ _)
      obtain ⟨z, hz⟩ := hr0 q (c - y) (by rw [map_sub, hy, sub_self])
      refine ⟨E.d q z, ⟨z, rfl⟩, ?_⟩
      change e.ε (q + 1) (E.d q z) = K.dv 0 q c
      rw [← e.comm, hz, map_sub, hyv, sub_zero]
end GlobalTheory.CompanionTheory.CechOne
