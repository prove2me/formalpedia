-- Prove2me | solution 1 for GlobalTheory.SpanGenLocus.exists_local_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:36:57.747509+00:00
-- url     : https://prove2.me/submissions/b5acf441-dfaa-4320-911b-586b223aef65

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule
import Theorems.hex_29.hex_f8.Thm_GlobalTheory_SpanGenLocus_notMem_support_quotient_iff
import Theorems.hex_46.hex_00.Thm_GlobalTheory_SpanGenLocus_linIndep_at_of_gen_at
import Theorems.hex_bd.hex_4e.Thm_GlobalTheory_SpanGenLocus_exists_gen_near

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PrimeSpectrum
open GlobalTheory.SpanGenLocus
namespace GlobalTheory.SpanGenLocus
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] {r : ℕ}
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) (s : Fin r → M)
    (p : PrimeSpectrum R) :
    ∃ f g : R, f ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum R, f ∉ q.asIdeal →
      (q ∉ Module.support R (M ⧸ Submodule.span R (Set.range s)) ↔ g ∉ q.asIdeal) := by
  obtain ⟨m, f, hfp, hfm⟩ := exists_gen_near p (hr p)
  have ha : ∀ i, ∃ a : Fin r → R, ∑ j, a j • m j = f • s i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun R).1 (hfm (s i))
  choose a ha using ha
  let A : Matrix (Fin r) (Fin r) R := Matrix.of fun j i => a i j
  have hK : ∀ u : Fin r → R, ∑ j, (A.mulVec u) j • m j = f • ∑ i, u i • s i := by
    intro u
    calc ∑ j, (A.mulVec u) j • m j = ∑ j, ∑ i, u i • (a i j • m j) := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_smul, mul_smul]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      _ = ∑ i, u i • ∑ j, a i j • m j := by rw [Finset.sum_comm]; simp [Finset.smul_sum]
      _ = ∑ i, u i • f • s i := by simp [ha]
      _ = f • ∑ i, u i • s i := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  refine ⟨f, A.det, hfp, fun q hfq => ?_⟩
  rw [notMem_support_quotient_iff]
  constructor
  · intro hgen
    have hgm : ∀ x : M, ∃ t ∉ q.asIdeal, t • x ∈ Submodule.span R (Set.range m) :=
      fun x => ⟨f, hfq, hfm x⟩
    have hcol : ∀ j, ∃ τ : R, τ ∉ q.asIdeal ∧ ∃ w : Fin r → R, A.mulVec w = Pi.single j τ := by
      intro j
      obtain ⟨t, ht, hts⟩ := hgen (m j)
      obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hts
      have h1 := hK w
      rw [hw] at h1
      have hsingle : ∑ k, (Pi.single j (f * t) : Fin r → R) k • m k = f • t • m j := by
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
        simp [mul_smul]
      obtain ⟨τ, hτ, hτc⟩ := linIndep_at_of_gen_at q (hr q) m hgm
        (A.mulVec w - Pi.single j (f * t)) (by
          simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h1, hsingle, sub_self])
      refine ⟨τ * (f * t), q.asIdeal.primeCompl.mul_mem hτ
        (q.asIdeal.primeCompl.mul_mem hfq ht), τ • w, ?_⟩
      funext k
      have hk := hτc k
      rw [Pi.sub_apply, mul_sub, sub_eq_zero] at hk
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hk]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_apply, hkj]
    choose τ hτ w hw using hcol
    let B : Matrix (Fin r) (Fin r) R := Matrix.of fun k j => w j k
    have hAB : A * B = Matrix.diagonal τ := by
      ext k j
      have h := congrFun (hw j) k
      simp only [Matrix.mulVec, dotProduct] at h
      rw [Matrix.mul_apply]
      simp only [B, Matrix.of_apply]
      rw [h, Matrix.diagonal_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_apply, hkj]
    have hprod : A.det * B.det ∉ q.asIdeal := by
      rw [← Matrix.det_mul, hAB, Matrix.det_diagonal]
      exact q.asIdeal.primeCompl.prod_mem (fun j _ => hτ j)
    exact fun hA => hprod (q.asIdeal.mul_mem_right _ hA)
  · intro hdet x
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hfm x)
    have hAu : A.mulVec (A.adjugate.mulVec v) = A.det • v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 := hK (A.adjugate.mulVec v)
    rw [hAu] at h1
    have h2 : ∑ j, (A.det • v) j • m j = (A.det * f) • x := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hv]
    refine ⟨A.det * f, q.asIdeal.primeCompl.mul_mem hdet hfq, ?_⟩
    rw [← h2, h1]
    exact Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, rfl⟩)
end GlobalTheory.SpanGenLocus
