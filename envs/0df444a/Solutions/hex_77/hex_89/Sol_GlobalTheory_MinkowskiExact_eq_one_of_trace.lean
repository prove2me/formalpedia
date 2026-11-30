-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.eq_one_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:23.123796+00:00
-- url     : https://prove2.me/submissions/ae97f4bb-1f1f-474a-9e41-e528cca972ff

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_a7.hex_58.Thm_GlobalTheory_MinkowskiExact_norm_root
import Theorems.hex_28.hex_cb.Thm_GlobalTheory_MinkowskiExact_card_roots
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (hm : m ≠ 0) (h : A ^ m = 1)
    (ht : A.trace = n) : A = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  rw [Matrix.trace_eq_sum_roots_charpoly] at ht
  have hre : ∀ z ∈ A.charpoly.roots, z.re ≤ 1 := fun z hz =>
    (Complex.re_le_norm z).trans (norm_root A hm h hz).le
  have hs : (A.charpoly.roots.map fun z => 1 - z.re).sum = 0 := by
    have := congrArg Complex.re ht
    rw [Multiset.sum_map_sub]
    have h2 := map_multiset_sum Complex.reAddGroupHom A.charpoly.roots
    simp only [Complex.coe_reAddGroupHom] at h2
    rw [h2] at this
    simp [card_roots, this]
  have h1 : ∀ z ∈ A.charpoly.roots, z = 1 := by
    intro z hz
    have h0 : 1 - z.re = 0 := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      linarith [hre w hw]) hs _ (Multiset.mem_map_of_mem _ hz)
    have h3 := norm_root A hm h hz
    have h4 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h3]; norm_num
    have h5 : z.re = 1 := by linarith
    rw [h5] at h4
    apply Complex.ext
    · simpa using h5
    · simpa using h4
  have hch : A.charpoly = (X - C 1) ^ n := by
    rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic,
      Multiset.eq_replicate.2 ⟨card_roots A, h1⟩]
    simp
  have hsq : Squarefree (minpoly ℂ A) := by
    have hsep : (X ^ m - C 1 : ℂ[X]).Separable :=
      separable_X_pow_sub_C 1 (by exact_mod_cast hm) one_ne_zero
    refine hsep.squarefree.squarefree_of_dvd (minpoly.dvd ℂ A ?_)
    simp [h]
  have hd : minpoly ℂ A ∣ X - C 1 := by
    rw [← hsq.dvd_pow_iff_dvd hn.ne', ← hch]
    exact A.minpoly_dvd_charpoly
  have := aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℂ A)
  simpa [sub_eq_zero] using this
end GlobalTheory.MinkowskiExact
