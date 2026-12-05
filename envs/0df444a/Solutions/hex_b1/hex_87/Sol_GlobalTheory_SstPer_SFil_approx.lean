-- Prove2me | solution 1 for GlobalTheory.SstPer.SFil.approx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:14:55.640008+00:00
-- url     : https://prove2.me/submissions/edcacfba-90bc-4571-b638-195a475d9343

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_82.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableInvariantBdRPlusBasisApprox
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_SstPer_SFil_cleared_map
import Theorems.hex_55.hex_1e.Thm_GlobalTheory_SstPer_SFil_exists_cleared
import Theorems.hex_e5.hex_d0.Thm_GlobalTheory_SstPer_SFil_texp_add
import Theorems.hex_0c.hex_80.Thm_GlobalTheory_SstPer_SFil_texp_sub_mem
import Theorems.hex_5e.hex_34.Thm_GlobalTheory_SstPer_SFil_texp_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.SstPer GlobalTheory.SstPer.SFil
theorem solution {l : ℕ} [Fact l.Prime] {S R : Type} [CommRing S] [IsDomain S] [CharZero S] [CommRing R]
    (z : ℤ_[l] →+* S) (q : ℚ →+* R) (f : S →+* R) {d : ℕ} (N : Matrix (Fin d) (Fin d) S) (hN : N ^ d = 0)
    (I : Ideal R) (k k' : ℕ) (s : S) (lam : R) (h : f s - (l : R) ^ k' * lam ∈ I) :
    ∃ (e : ℕ) (Λ Λ' : Matrix (Fin d) (Fin d) S), Λ * Λ' = (l : S) ^ (2 * e) • (1 : Matrix (Fin d) (Fin d) S) ∧
      ∀ i j, (Λ.map f - (l : R) ^ e • texp q (N.map f) (-(q ((l : ℚ) ^ k)⁻¹ * lam))) i j ∈ I := by
  obtain ⟨e, a, ha⟩ := exists_cleared (l := l) (k + k') d
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have ha' : ∀ i < d, ((i.factorial : S) * (l : S) ^ ((k + k') * i)) * z (a i) = (l : S) ^ e := fun i hi => by
    simpa only [map_mul, map_pow, map_natCast] using congrArg z (ha i hi)
  refine ⟨e, ∑ i ∈ Finset.range d, (z (a i) * (-s) ^ i) • N ^ i, ∑ i ∈ Finset.range d, (z (a i) * s ^ i) • N ^ i,
    ?_, fun i j => ?_⟩
  · have hinj := IsFractionRing.injective S (FractionRing S)
    apply Matrix.map_injective hinj
    have hN' : (N.map (algebraMap S (FractionRing S))) ^ d = 0 := by
      change ((algebraMap S (FractionRing S)).mapMatrix N) ^ d = 0
      rw [← map_pow, hN, map_zero]
    change Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, cleared_map (algebraMap ℚ _) _ N hl _ _ _ ha', cleared_map (algebraMap ℚ _) _ N hl _ _ _ ha',
      Matrix.smul_mul, Matrix.mul_smul, texp_add _ _ hN', map_neg, mul_neg, neg_add_cancel, texp_zero, smul_smul,
      ← pow_add, two_mul]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · rw [cleared_map q f N hl _ _ _ ha', ← smul_sub, Matrix.smul_apply, smul_eq_mul]
    refine I.mul_mem_left _ (texp_sub_mem q _ I ?_ i j)
    have h2 : q ((l : ℚ) ^ k)⁻¹ = q ((l : ℚ) ^ (k + k'))⁻¹ * (l : R) ^ k' := by
      have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast hl
      rw [← map_natCast q l, ← map_pow, ← map_mul]
      congr 1
      field_simp
      ring
    have h3 := I.mul_mem_left (-q ((l : ℚ) ^ (k + k'))⁻¹) h
    convert h3 using 1
    rw [h2, map_neg]
    ring
