-- Prove2me | solution 1 for GlobalTheory.LevelHecke.AboveSum.finsum_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:22.334911+00:00
-- url     : https://prove2.me/submissions/6261a82f-2d95-4f95-8392-4f52b9c97b4b

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplane
import Theorems.hex_b0.hex_6c.Thm_GlobalTheory_LevelHecke_AboveSum_mem_of_one
import Theorems.hex_72.hex_56.Thm_GlobalTheory_LevelHecke_AboveSum_smul_mem_ker
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_LevelHecke_AboveSum_sub_mem_ker
import Theorems.hex_33.hex_1c.Thm_GlobalTheory_LevelHecke_AboveSum_eq_of_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.AboveSum
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
namespace GlobalTheory.LevelHecke.AboveSum
theorem _root_.solution : ∀ (R V k W M : Type) [CommRing R] [AddCommGroup V] [Module R V] [Field k] [AddCommGroup W] [Module k W] [AddCommMonoid M] (res : R →+* k) (t : R) (p : Pr R V k) (π : V → W) (φ : Module.Dual k W) (q : W → Pr R V k) (Φ : Pr R V k → M), Function.Surjective res → res t = 0 → (∀ x : V, t • x = 0 → x = 0) → (∀ s x, res s ≠ 0 → s • x ∈ p.L → x ∈ p.L) → Red res t p.L π → (∀ x ∈ p.L, p.f x = φ (π x)) → (∀ w, φ w = 1 → (q w).Ok res ∧ (q w).IsKer p.L ∧ ∃ e, (q w).f e = 1 ∧ π (t • e) = w) → ∑ᶠ q' ∈ {q' | Pr.Inc res t p q'}, Φ q' = ∑ᶠ w ∈ {w | φ w = 1}, Φ (q w) := by
  intro R V k W M _ _ _ _ _ _ _ res t p π φ q Φ hres ht htf hsat hred hf hq
  symm
  refine finsum_mem_eq_of_bijOn q ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro w hw
    obtain ⟨h1, h2, e, h3, h4⟩ := hq w hw
    refine ⟨h1, h2, e, h3, ?_⟩
    rw [hf _ (smul_mem_ker h1 h2 ht h3), h4]
    exact hw
  · intro w hw w' hw' hww
    obtain ⟨h1, h2, e, h3, h4⟩ := hq w hw
    obtain ⟨-, -, e', h3', h4'⟩ := hq w' hw'
    rw [← hww] at h3'
    have hd : e + (-1 : R) • e' ∈ p.L :=
      sub_mem_ker h1 h2 h3' (mem_of_one h1 h3) (by rw [map_one, h3])
    have e0 : t • e = t • e' + t • (e + (-1 : R) • e') := by
      rw [neg_smul, one_smul, smul_add, smul_neg]; abel
    rw [← h4, ← h4', e0, hred.add _ (smul_mem_ker h1 h2 ht h3') _ (p.L.smul_mem _ hd), hred.smul _ _ hd, ht,
      zero_smul, add_zero]
  · rintro q' ⟨h1', h2', e', h3', h4'⟩
    have hm' := smul_mem_ker h1' h2' ht h3'
    have hw : φ (π (t • e')) = 1 := by rw [← hf _ hm', h4']
    refine ⟨π (t • e'), hw, ?_⟩
    obtain ⟨h1, h2, e, h3, h4⟩ := hq _ hw
    have hm := smul_mem_ker h1 h2 ht h3
    have h0 : π (t • e + (-1 : R) • t • e') = 0 := by
      rw [hred.add _ hm _ (p.L.smul_mem _ hm'), hred.smul _ _ hm', h4, map_neg, map_one, neg_smul, one_smul,
        add_neg_cancel]
    obtain ⟨y, hy, s, hs, hsy⟩ := (hred.ker _ (p.L.add_mem hm (p.L.smul_mem _ hm'))).1 h0
    have h5 : s • (e - e') - y = 0 := by
      apply htf
      rw [smul_sub, ← hsy, smul_comm t s, neg_smul, one_smul, smul_sub t, sub_eq_add_neg (t • e), sub_self]
    refine eq_of_ker hres h1 h2 h1' h2' h3 h3' (hsat s _ hs ?_)
    rw [sub_eq_zero.1 h5]; exact hy
end GlobalTheory.LevelHecke.AboveSum
