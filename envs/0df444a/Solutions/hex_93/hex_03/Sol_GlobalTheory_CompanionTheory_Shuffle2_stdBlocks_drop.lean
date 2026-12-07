-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Shuffle2.stdBlocks_drop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:37:00.553983+00:00
-- url     : https://prove2.me/submissions/9d77d337-5a5a-4a5a-bce9-2450a60b393c

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
namespace GlobalTheory.CompanionTheory.Shuffle2
section Sums
variable {r c : ℕ}
theorem sum_castLE_eq (f : Fin c → ℕ) (t : Fin c) :
    ∑ a : Fin (t : ℕ), f (Fin.castLE t.2.le a) = ∑ j, if j < t then f j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => Fin.castLE t.2.le a) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.mpr (by simp)
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro j hj
    have hjt : (j : ℕ) < t := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
    exact ⟨⟨j, hjt⟩, Finset.mem_univ _, rfl⟩
  · intro a _
    rfl
end Sums
end GlobalTheory.CompanionTheory.Shuffle2
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
namespace GlobalTheory.CompanionTheory.Shuffle2
section Sums
variable {r c : ℕ}
private theorem sumRange_lemma {M : Type} [AddCommMonoid M] (ι : Fin r ↪o Fin c) (g : Fin c → M)
    (hg : ∀ j, (¬ ∃ i, ι i = j) → g j = 0) : ∑ j, g j = ∑ i, g (ι i) := by
  rw [← Finset.sum_image (fun a _ b _ h => ι.injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro j _ hj
  exact hg j fun ⟨i, e⟩ => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)
end Sums
end GlobalTheory.CompanionTheory.Shuffle2
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
namespace GlobalTheory.CompanionTheory.Shuffle2
section Sums
variable {r c : ℕ}
theorem sum_partial (ι : Fin r ↪o Fin c) (b : Fin c → ℕ) (hz : ∀ j, (¬ ∃ i, ι i = j) → b j = 0) (i : Fin r) :
    ∑ a : Fin (ι i : ℕ), b (Fin.castLE (ι i).2.le a) = ∑ a : Fin (i : ℕ), b (ι (Fin.castLE i.2.le a)) := by
  rw [sum_castLE_eq b (ι i), sum_castLE_eq (fun a => b (ι a)) i,
    sumRange_lemma ι (fun j => if j < ι i then b j else 0) (fun j hj => by simp [hz j hj])]
  simp only [ι.lt_iff_lt]
end Sums
end GlobalTheory.CompanionTheory.Shuffle2
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Shuffle2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r c N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ι : Fin r ↪o Fin c) (b : Fin c → ℕ) (hb : ∑ j, b j = N) (hb' : ∑ i, b (ι i) = N)
  (hz : ∀ j, (¬ ∃ i, ι i = j) → b j = 0)
include hz
theorem solution (i : Fin r) (x : Fin (b (ι i))) :
    stdBlocks b hb ⟨ι i, x⟩ = stdBlocks (fun i => b (ι i)) hb' ⟨i, x⟩ := by
  apply Fin.ext
  simp only [GlobalTheory.SmGL.stdBlocks, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  rw [sum_partial ι b hz i]
