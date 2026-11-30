-- Prove2me | solution 1 for LateralTheory.EWeil.AdicKerPf.AdicKer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:08.256957+00:00
-- url     : https://prove2.me/submissions/6e55ce48-8573-4801-9aa8-6860b3ebee02

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_39.hex_a2.Def_Development_EtaleCohomology_WeilConjectures_AdicKerPf
import Theorems.hex_d1.hex_5a.Thm_LateralTheory_EWeil_AdicKerPf_comp
import Theorems.hex_3c.hex_d5.Thm_LateralTheory_EWeil_AdicKerPf_smul_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC LateralTheory.KummerTheory
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicKerPf
namespace LateralTheory.EWeil.AdicKerPf
theorem _root_.solution : LateralTheory.KummerTheory.AdicKer := by
  intro hA l _ E i hB hFin n b x hx
  change x.1 b = 0 at hx
  obtain ⟨u, d, hBk⟩ := hB b
  let S : ℕ → Type 1 := fun a => {w : Ht (l ^ a) E n i // u a n w = x.1 (b + a)}
  let f : ∀ a, S (a + 1) → S a := fun a w => ⟨red (l ^ (a + 1)) (l ^ a) E n i w.1, by
    rw [← (hBk a n).2.2.2.2.2 w.1, w.2]; exact x.2 (b + a)⟩
  let F : ℕᵒᵖ ⥤ Type 1 := Functor.ofOpSequence (X := S) fun a => TypeCat.ofHom (f a)
  haveI : ∀ j, Finite (F.obj j) := fun j => by
    haveI := hFin j.unop n
    exact (inferInstance : Finite (S j.unop))
  haveI : ∀ j, Nonempty (F.obj j) := fun j => by
    have h0 : red (l ^ (b + j.unop)) (l ^ b) E n i (x.1 (b + j.unop)) = 0 := by
      rw [comp hA x (b + j.unop) b (by omega)]; exact hx
    obtain ⟨w, hw⟩ := ((hBk j.unop n).1 (x.1 (b + j.unop))).1 h0
    exact ⟨(⟨w, hw⟩ : S j.unop)⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  let y : Hl l E n i := ⟨fun a => (show S a from s (op a)).1, fun a => by
    have := hs (homOfLE (Nat.le_succ a)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at this
    exact congrArg Subtype.val this⟩
  refine ⟨y, Subtype.ext (funext fun m => ?_)⟩
  change x.1 m = ((l : ℤ_[l]) ^ b) • y.1 m
  rw [smul_pow]
  rcases le_or_gt m b with h | h
  · have hxm : x.1 m = 0 := by
      rw [← comp hA x b m h]
      exact (congrArg (red (l ^ b) (l ^ m) E n i) hx).trans (map_zero _)
    rw [hxm]
    obtain ⟨c, hc⟩ := pow_dvd_pow l h
    change 0 = (l ^ b : ℕ) • (show Ht (l ^ m) E n i from y.1 m)
    rw [← Nat.cast_smul_eq_nsmul (ZMod (l ^ m)), hc, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_smul]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have h1 : u a n (y.1 a) = x.1 (b + a) := (show S a from s (op a)).2
    rw [← h1, ← comp hA y (b + a) a (by omega)]
    exact (hBk a n).2.2.2.1 (y.1 (b + a))
end LateralTheory.EWeil.AdicKerPf
