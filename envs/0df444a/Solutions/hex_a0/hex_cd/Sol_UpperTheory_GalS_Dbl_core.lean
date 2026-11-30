-- Prove2me | solution 1 for UpperTheory.GalS.Dbl.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:36:44.193317+00:00
-- url     : https://prove2.me/submissions/26eeb982-d97a-434b-9e68-b522997e6ad9

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
import Theorems.hex_30.hex_aa.Thm_UpperTheory_GalS_Dbl_span_mul_mem
import Theorems.hex_95.hex_41.Thm_UpperTheory_GalS_Dbl_span_pair
import Theorems.hex_27.hex_02.Thm_UpperTheory_GalS_Dbl_hankel_zero
import Theorems.hex_3d.hex_a1.Thm_UpperTheory_GalS_Dbl_hankel_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix
namespace UpperTheory.GalS.Dbl
theorem _root_.solution {O K k Γ : Type} [CommRing O] [Field K] [Field k] [Monoid Γ] (f : O →+* K) (hf : Function.Injective f)
    (res : O →+* k) (hres : Function.Surjective res) {a t d u : ℕ} (ha : 2 ≤ a) (hdu : d + u < a + t)
    (r : Γ →* Matrix (Fin (a + t)) (Fin (a + t)) O) (σ : Γ →* Matrix (Fin d) (Fin d) K) (υ : Γ →* Matrix (Fin u) (Fin u) K)
    (ρ : Γ →* Matrix (Fin a) (Fin a) k) (χ : Fin t → Γ →* k) (hχ : Function.Injective χ)
    (hρ : Submodule.span k (Set.range ρ) = ⊤)
    (h1 : ∀ g, f (r g).trace = 2 * (σ g).trace + (υ g).trace)
    (h2 : ∀ g, res (r g).trace = (ρ g).trace + ∑ j, χ j g) (ν : Fin (a + t) → k) (hν : Function.Injective ν) : False := by
  letI := f.toAlgebra
  letI := res.toAlgebra
  let Φ := r.prod ((σ.prod υ).prod (ρ.prod (Pi.monoidHom χ)))
  let S := Submodule.span O (Set.range Φ)
  have hS : ∀ p ∈ S, f p.1.trace = 2 * p.2.1.1.trace + p.2.1.2.trace ∧ res p.1.trace = p.2.2.1.trace + ∑ j, p.2.2.2 j := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨h1 g, h2 g⟩
    | zero => simp
    | add _ _ _ _ h h' =>
      simp only [Prod.fst_add, Prod.snd_add, trace_add, map_add, h.1, h.2, h'.1, h'.2, Pi.add_apply, Finset.sum_add_distrib]
      constructor <;> ring
    | smul c _ _ h =>
      have a1 : ∀ z : K, c • z = f c * z := fun z => Algebra.smul_def c z
      have a2 : ∀ z : k, c • z = res c * z := fun z => Algebra.smul_def c z
      simp only [Prod.smul_fst, Prod.smul_snd, trace_smul, smul_eq_mul, map_mul, h.1, h.2, Pi.smul_apply, a1, a2,
        ← Finset.mul_sum]
      constructor <;> ring
  have hl : ∀ q ∈ Submodule.span k (Set.range (ρ.prod (Pi.monoidHom χ))), ∃ p ∈ S, p.2.2 = q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨Φ g, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
    | zero => exact ⟨0, S.zero_mem, rfl⟩
    | add _ _ _ _ h h' => obtain ⟨p, hp, rfl⟩ := h; obtain ⟨p', hp', rfl⟩ := h'; exact ⟨_, S.add_mem hp hp', rfl⟩
    | smul c _ _ h =>
      obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨c, rfl⟩ := hres c
      exact ⟨_, S.smul_mem c hp, (algebraMap_smul k c p.2.2).symm⟩
  obtain ⟨p, hp, e⟩ := hl _ (span_pair ha ρ χ hχ hρ (diagonal fun i => ν (Fin.castAdd t i)) fun j => ν (Fin.natAdd a j))
  have hpow : ∀ m : ℕ, p ^ m ∈ S := fun m => by
    induction m with
    | zero => exact Submodule.subset_span ⟨1, by rw [map_one, pow_zero]⟩
    | succ m ih => rw [pow_succ]; exact span_mul_mem Φ ih hp
  let Hm : Matrix (Fin (a + t)) (Fin (a + t)) O := Matrix.of fun i j => (p.1 ^ ((i : ℕ) + j)).trace
  have e1 : f.mapMatrix Hm = Matrix.of fun i j : Fin (a + t) =>
      2 * (p.2.1.1 ^ ((i : ℕ) + j)).trace + (p.2.1.2 ^ ((i : ℕ) + j)).trace := by
    ext i j; exact (hS _ (hpow _)).1
  have e2 : res.mapMatrix Hm = Matrix.of fun i j : Fin (a + t) => ∑ c, ν c ^ ((i : ℕ) + j) := by
    ext i j
    have := (hS _ (hpow ((i : ℕ) + j))).2
    simp only [Prod.pow_snd, Prod.pow_fst, e, diagonal_pow, trace_diagonal, Pi.pow_apply] at this
    rw [of_apply, Fin.sum_univ_add]
    exact this
  have z : Hm.det = 0 := hf (by rw [RingHom.map_det, e1, hankel_zero hdu, map_zero])
  exact hankel_ne ν hν (by rw [← e2, ← RingHom.map_det, z, map_zero])
end UpperTheory.GalS.Dbl
