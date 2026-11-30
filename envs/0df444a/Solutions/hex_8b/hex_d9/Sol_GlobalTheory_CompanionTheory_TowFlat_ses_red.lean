-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.ses_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:47.545959+00:00
-- url     : https://prove2.me/submissions/641b7938-1ab6-433a-af21-19c84508988a

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Theorems.hex_f3.hex_47.Thm_GlobalTheory_CompanionTheory_TowFlat_mem_lpow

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution {l e : ℕ} {L : Cx.{1} W} (hL : FlatL l e L) {a b c : ℕ} (hc : a + b = c) (he : c ≤ e)
    (ha : a ≤ c) (hb : b ≤ c) : Ses (nug l L ha) (redg l L hb) := by
  have hb' : c - a = b := by omega
  refine ⟨fun i => (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun i x => ?_, fun i x => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : Submodule.Quotient.mk (((l : W) ^ (c - a)) • y) = (0 : (quo l L c).X i) := hx
    rw [hb'] at h1
    obtain ⟨t, ht⟩ := mem_lpow.1 ((Submodule.Quotient.mk_eq_zero _).1 h1)
    have h2 : ((l : W) ^ b) • (y - ((l : W) ^ a) • t) = 0 := by
      rw [smul_sub, smul_smul, ← pow_add, Nat.add_comm b a, hc, ht, sub_self]
    obtain ⟨s, hs⟩ := mem_lpow.1 ((hL i).2 (e - b) b (by omega) _ h2)
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_lpow.2 ⟨((l : W) ^ (e - b - a)) • s + t, ?_⟩)
    rw [smul_add, smul_smul, ← pow_add, show a + (e - b - a) = e - b by omega, hs, sub_add_cancel]
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    constructor
    · intro hx
      have h1 : Submodule.Quotient.mk t = (0 : (quo l L b).X i) := hx
      obtain ⟨s, rfl⟩ := mem_lpow.1 ((Submodule.Quotient.mk_eq_zero _).1 h1)
      refine ⟨Submodule.Quotient.mk s, ?_⟩
      change Submodule.Quotient.mk (((l : W) ^ (c - a)) • s) = _
      rw [hb']
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h1 : Submodule.Quotient.mk (((l : W) ^ (c - a)) • y) = (Submodule.Quotient.mk t : (quo l L c).X i) := hy
      rw [hb'] at h1
      rw [← h1]
      change Submodule.Quotient.mk (((l : W) ^ b) • y) = (0 : (quo l L b).X i)
      exact (Submodule.Quotient.mk_eq_zero _).2 (mem_lpow.2 ⟨y, rfl⟩)
end GlobalTheory.CompanionTheory.TowFlat
