-- Prove2me | solution 2 for GlobalTheory.CuspDescent.exists_indep_comb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:07:37.836014+00:00
-- url     : https://prove2.me/submissions/97dec4ed-a35b-4150-80c1-0941f9b59ac2

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReading
import Definitions.hex_91.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndependeStatement
import Definitions.hex_6f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
theorem _root_.solution {K R V : Type} [Field K] [AddCommGroup R] [Module K R] [AddCommGroup V] [Module ℂ V]
    (σ : K →+* ℂ) (ρ : R →ₛₗ[σ] V) (S : Submodule K R) {P : V} (hP : P ∈ Submodule.span ℂ (ρ '' (S : Set R))) :
    ∃ (m : ℕ) (e : Fin m → ℂ) (f : Fin m → R), (∀ i, f i ∈ S) ∧
      (∀ c : Fin m → K, ∑ i, σ (c i) * e i = 0 → c = 0) ∧ P = ∑ i, e i • ρ (f i) := by
  classical
  obtain ⟨m, e, g, hg⟩ := Submodule.mem_span_set'.1 hP
  have hpre : ∀ i, ∃ r ∈ S, ρ r = (g i : V) := fun i => by
    obtain ⟨r, hr, h⟩ := (g i).2; exact ⟨r, hr, h⟩
  choose f hf hfg using hpre
  have hP' : P = ∑ i, e i • ρ (f i) := by rw [← hg]; simp only [hfg]
  clear hg hfg g
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hind : ∀ c : Fin m → K, ∑ i, σ (c i) * e i = 0 → c = 0
    · exact ⟨m, e, f, hf, hind, hP'⟩
    · push_neg at hind
      obtain ⟨c, hc, hne⟩ := hind
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      cases m with
      | zero => exact j.elim0
      | succ m' =>
        have hσ : σ (c j) ≠ 0 := (map_ne_zero σ).2 hj
        rw [Fin.sum_univ_succAbove _ j] at hc
        have key' : ∑ i, e (j.succAbove i) * σ (c (j.succAbove i) / c j) = - e j := by
          simp only [map_div₀]
          have h2 : ∑ i, e (j.succAbove i) * (σ (c (j.succAbove i)) / σ (c j))
              = (∑ i, σ (c (j.succAbove i)) * e (j.succAbove i)) / σ (c j) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h2, div_eq_iff hσ]
          linear_combination hc
        refine ih m' (Nat.lt_succ_self _) (fun i => e (j.succAbove i))
          (fun i => f (j.succAbove i) - (c (j.succAbove i) / c j) • f j)
          (fun i => S.sub_mem (hf _) (S.smul_mem _ (hf j))) ?_
        rw [hP', Fin.sum_univ_succAbove _ j]
        simp only [map_sub, map_smulₛₗ, smul_sub, Finset.sum_sub_distrib, smul_smul]
        rw [← Finset.sum_smul, key', neg_smul, sub_neg_eq_add, add_comm]
