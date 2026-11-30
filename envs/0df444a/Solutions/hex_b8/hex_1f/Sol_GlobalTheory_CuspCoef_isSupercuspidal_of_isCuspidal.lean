-- Prove2me | solution 1 for GlobalTheory.CuspCoef.isSupercuspidal_of_isCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:58:00.941955+00:00
-- url     : https://prove2.me/submissions/8477d439-7455-4cbb-accd-8cd9ae0e76d6

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_59.hex_a9.Thm_GlobalTheory_CuspCoef_exists_unif
import Theorems.hex_87.hex_b9.Thm_GlobalTheory_CuspCoef_eventually_vanish
import Theorems.hex_65.hex_1b.Thm_GlobalTheory_CuspCoef_gap_sum
import Theorems.hex_52.hex_45.Thm_GlobalTheory_CuspCoef_torusElt_const_mem_center
import Theorems.hex_04.hex_f8.Thm_GlobalTheory_CuspCoef_torusElt_eq_mul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_SmGL_CuspMax_isCuspidal_iff_maximal
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_SmGL_isSmooth_smoothRep
import Theorems.hex_ae.hex_a0.Thm_GlobalTheory_SmoothRiesz_finite_orbit
import Theorems.hex_90.hex_9f.Thm_GlobalTheory_SortedCartan_cartan_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
open GlobalTheory.GLDoubling
namespace GlobalTheory.CuspCoef
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), GlobalTheory.SmGL.IsCuspidal π → GlobalTheory.PRep.IsSupercuspidal π := by
  intro k _ _ _ _ N V _ _ π hπ
  obtain ⟨hsm, hJ⟩ := (CuspMax.isCuspidal_iff_maximal k N V π).1 hπ
  refine ⟨hsm, fun v l hl => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_unif k
  have hKc : IsCompact (KO k (Fin N) : Set (GL (Fin N) k)) := GlobalTheory.SplitFlip.isCompact_KO
  have hOv : ((fun g => π g v) '' (KO k (Fin N) : Set (GL (Fin N) k))).Finite :=
    GlobalTheory.SmoothRiesz.finite_orbit π hsm _ hKc v
  have hOl : ((fun g => π.dual g l) '' (KO k (Fin N) : Set (GL (Fin N) k))).Finite := by
    refine ((GlobalTheory.SmoothRiesz.finite_orbit (smoothRep π.dual) (isSmooth_smoothRep _) _ hKc
      ⟨l, hl⟩).image Subtype.val).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  have hS := hOv.prod (hOl.prod (Set.finite_Ioo 0 N))
  have hall : ∀ᶠ M : ℕ in atTop, ∀ p ∈ ((fun g => π g v) '' (KO k (Fin N) : Set (GL (Fin N) k))) ×ˢ
      (((fun g => π.dual g l) '' (KO k (Fin N) : Set (GL (Fin N) k))) ×ˢ Set.Ioo 0 N),
      ∀ ν : Fin N → ℤ, Antitone ν → ∀ (h0 : 0 < p.2.2) (h1 : p.2.2 < N),
        (M : ℤ) ≤ ν ⟨p.2.2 - 1, by omega⟩ - ν ⟨p.2.2, h1⟩ → p.2.1 (π (torusElt k (Fin N) ϖ ν) p.1) = 0 := by
    refine (Filter.eventually_all_finite hS).2 fun p hp => ?_
    have hm : IsOpen {g | π.dual g p.2.1 = p.2.1} := by
      obtain ⟨g, -, hg⟩ := hp.2.1
      rw [← hg]
      exact smoothPart_stable π.dual g l hl
    filter_upwards [eventually_vanish hϖ π hJ p.1 p.2.1 hm p.2.2 hp.2.2.1 hp.2.2.2] with M hM ν hν h0 h1 hgp
    exact hM ν hν hgp
  obtain ⟨M, hM⟩ := hall.exists
  let F : Finset (Fin N → ℤ) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (N * M)
  let C : Set (GL (Fin N) k) := ⋃ μ ∈ F,
    (fun p : GL (Fin N) k × GL (Fin N) k => p.1 * torusElt k (Fin N) ϖ μ * p.2) ''
      ((KO k (Fin N) : Set (GL (Fin N) k)) ×ˢ (KO k (Fin N) : Set (GL (Fin N) k)))
  refine ⟨C, F.isCompact_biUnion fun μ _ => (hKc.prod hKc).image (by fun_prop), fun g hg => ?_⟩
  obtain ⟨ν, hν, κ, hκ, κ', hκ', rfl⟩ := GlobalTheory.SortedCartan.cartan_antitone k N ϖ hϖ g

  have hgap : ∀ (r : ℕ) (h0 : 0 < r) (h1 : r < N), ν ⟨r - 1, by omega⟩ - ν ⟨r, h1⟩ < M := by
    intro r h0 h1
    by_contra hc
    refine hg ?_
    have := hM (π κ' v, π.dual κ⁻¹ l, r) ⟨⟨κ', hκ', rfl⟩, ⟨κ⁻¹, inv_mem hκ, rfl⟩, h0, h1⟩ ν hν h0 h1 (not_lt.1 hc)
    simpa [Representation.dual_apply, Module.Dual.transpose_apply, ← Module.End.mul_apply,
      ← map_mul, mul_assoc] using this
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, one_mem _, κ * torusElt k (Fin 0) ϖ ν * κ', ?_, by simp⟩
    exact Set.mem_biUnion (x := ν) (Fintype.mem_piFinset.2 fun i => i.elim0) ⟨(κ, κ'), ⟨hκ, hκ'⟩, rfl⟩
  · let c : ℤ := ν ⟨N - 1, by omega⟩
    have hμ : (fun i => ν i - c) ∈ F := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have := hν (show i ≤ (⟨N - 1, by omega⟩ : Fin N) from Fin.le_iff_val_le_val.2 (by simp; omega))
        simp only [c]
        omega
      · have h := gap_sum M ν hgap (N - 1 - i) i (by omega)
        have e : (⟨(i : ℕ) + (N - 1 - i), by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [e] at h
        have h2 : ((N - 1 - (i : ℕ) : ℕ) : ℤ) * M ≤ (N : ℤ) * M :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        simp only [c]
        exact le_trans (by simpa using h) h2
    refine ⟨torusElt k (Fin N) ϖ (fun _ => c), torusElt_const_mem_center ϖ c,
      κ * torusElt k (Fin N) ϖ (fun i => ν i - c) * κ',
      Set.mem_biUnion hμ ⟨(κ, κ'), ⟨hκ, hκ'⟩, rfl⟩, ?_⟩
    rw [torusElt_eq_mul ϖ ν c]
    have hz := Subgroup.mem_center_iff.1 (torusElt_const_mem_center (k := k) (N := N) ϖ c) κ
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hz]
end GlobalTheory.CuspCoef
