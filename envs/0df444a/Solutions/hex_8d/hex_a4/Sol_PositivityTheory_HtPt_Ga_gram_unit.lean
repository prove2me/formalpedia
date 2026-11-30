-- Prove2me | solution 1 for PositivityTheory.HtPt.Ga.gram_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:13:36.938868+00:00
-- url     : https://prove2.me/submissions/8f559531-6a5b-4f19-82c7-074b86408b9f

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Theorems.hex_d1.hex_05.Thm_PositivityTheory_HtPt_Ga_exists_left_inv
import Theorems.hex_a3.hex_bc.Thm_PositivityTheory_HtPt_Ga_exists_of_map_eq_one
import Theorems.hex_02.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_mul_dualInt_eq
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_HT_different_generator_dualInt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
namespace PositivityTheory.HtPt.Ga
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [Field K] [Algebra A K] [CharZero K] (hAK : Function.Injective (algebraMap A K)) (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (σ : E →+* K) (d : A), (∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range) → GeneratesDiff σ d → ∃ G H Z Z' : Matrix (Fin N) (Fin N) A, (∀ i j, algebraMap A K (G i j) = D.gram σ d i j) ∧ G * H = 1 + ((p : A) ^ R) • Z ∧ H * G = 1 + ((p : A) ^ R) • Z' := by
  intro A K _ _ _ _ hAK E _ _ c hc p R N _ Ω _ _ _ _ D σ d hσ hd
  classical
  obtain ⟨-, hrange, u, hu⟩ := GlobalTheory.CompanionTheory.Ar.HT.different_generator_dualInt A K E σ d hAK hσ hd
  choose g hg using hrange
  set T := algebraMap A K with hT
  set b := RingOfIntegers.basis E with hb
  let Gm : Matrix (Fin N) (Fin N) A := Matrix.of fun i j =>
    ∑ k, g k * (((D.e (Pi.single i (b k)) (Pi.single j 1)).val : ℕ) : A)
  let I : Ideal A := Ideal.span {(p : A) ^ R}
  let mkB := Ideal.Quotient.mk I
  haveI : NeZero (p ^ R) := ⟨by have := (Fact.out : p.Prime).pos; positivity⟩
  have hzero : (Int.castRingHom (A ⧸ I)) ((p ^ R : ℕ) : ℤ) = 0 := by
    show ((((p ^ R : ℕ) : ℤ)) : A ⧸ I) = 0
    rw [Int.cast_natCast, Nat.cast_pow, ← map_natCast mkB, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let φ : ZMod (p ^ R) →+* A ⧸ I :=
    (Ideal.Quotient.lift (Ideal.span {((p ^ R : ℕ) : ℤ)}) (Int.castRingHom (A ⧸ I)) (by
      intro a ha
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hzero, mul_zero])).comp (Int.quotientSpanNatEquivZMod (p ^ R)).symm.toRingHom
  have hφ : ∀ z : ZMod (p ^ R), φ z = mkB ((z.val : ℕ) : A) := by
    intro z
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, map_natCast]
  have hinj : Function.Injective T.rangeRestrict := fun x y h => hAK (by
    have := congrArg Subtype.val h
    simpa using this)
  let eA : A ≃+* T.range := RingEquiv.ofBijective T.rangeRestrict ⟨hinj, T.rangeRestrict_surjective⟩
  let σ' : 𝓞 E →+* T.range := (σ.comp (algebraMap (𝓞 E) E)).codRestrict T.range (fun a => hσ a)
  let ψ : 𝓞 E →+* A := eA.symm.toRingHom.comp σ'
  have hψ : ∀ a, T (ψ a) = σ a := by
    intro a
    have := congrArg Subtype.val (eA.apply_symm_apply (σ' a))
    exact this
  let s : 𝓞 E →+* A ⧸ I := mkB.comp ψ
  let cc : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → A ⧸ I := fun k => mkB (g k)
  let uB : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → A ⧸ I := fun k => mkB (u k)
  have hu' : ∑ k, uB k * cc k = 1 := by
    have : ∑ k, u k * g k = 1 := by
      apply hAK
      rw [map_sum, map_one, ← hu]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hg]
    simp only [uB, cc, ← map_mul, ← map_sum, this, map_one]
  have hcc : ∀ (a : 𝓞 E) l, ∑ k, cc k * (((b.repr (a * b k) l : ℤ)) : A ⧸ I) = s a * cc l := by
    intro a l
    have : ∑ k, g k * (((b.repr (a * b k) l : ℤ)) : A) = ψ a * g l := by
      apply hAK
      rw [map_sum, map_mul, hψ, hg, mul_left_comm, ← map_mul, GlobalTheory.CompanionTheory.Ar.HT.ProjEig.mul_dualInt_eq,
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul T, hg, map_mul σ, map_intCast σ, map_intCast T]
      ring
    simp only [cc, s, RingHom.comp_apply, ← map_intCast mkB, ← map_mul, ← map_sum, this]
  have hc' : ∀ a, RingOfIntegers.mapRingEquiv c (RingOfIntegers.mapRingEquiv c a) = a := by
    intro a
    apply RingOfIntegers.ext
    simp [hc]
  obtain ⟨β, hβ⟩ := exists_left_inv φ (RingOfIntegers.mapRingEquiv c) hc' D.e D.adj D.e_surj s cc uB hu' hcc
  have hΓ : mkB.mapMatrix Gm = Matrix.of fun i j =>
      ∑ k, cc k * φ (D.e (Pi.single i (b k)) (Pi.single j 1)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Gm, map_sum, map_mul, hφ, cc]
  have hβΓ : β * mkB.mapMatrix Gm = 1 := by
    rw [hΓ]
    ext j₀ j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Matrix.of_apply] using hβ j₀ j
  choose Hf hHf using fun ij : Fin N × Fin N => Ideal.Quotient.mk_surjective (I := I) (β ij.1 ij.2)
  let H : Matrix (Fin N) (Fin N) A := Matrix.of fun i j => Hf (i, j)
  have hH : mkB.mapMatrix H = β := by
    ext i j
    simp [H, hHf, mkB]
  obtain ⟨Z, hZ⟩ := exists_of_map_eq_one ((p : A) ^ R) (Gm * H) (by
    rw [map_mul, hH]
    exact mul_eq_one_comm.1 hβΓ)
  obtain ⟨Z', hZ'⟩ := exists_of_map_eq_one ((p : A) ^ R) (H * Gm) (by
    rw [map_mul, hH]
    exact hβΓ)
  refine ⟨Gm, H, Z, Z', ?_, hZ, hZ'⟩
  intro i j
  simp only [Gm, Matrix.of_apply, map_sum, map_mul, map_natCast, hg]
  unfold GlobalTheory.CompanionTheory.Ar.HT.HTChart.gram
  rfl
end PositivityTheory.HtPt.Ga
