-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.subDeg_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:14:50.132774+00:00
-- url     : https://prove2.me/submissions/4fac34b6-1efd-4612-a47c-a25d4d7d872e

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_aa.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiGrAlg
import Theorems.hex_94.hex_e1.Thm_PositivityTheory_HtPt_Ci_subDeg_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution [FiniteDimensional K V] (C : ACurve K) {Λ : C.I → AddSubgroup V} (hΛ : IsBun C Λ)
    (β : Module.Basis (Fin n) K V) (b : C.I → Module.Basis (Fin n) K V) (hb : ∀ i, IsLatOf C i (b i) (Λ i))
    (s : Fin n) (tri : ∀ i (k l : Fin n), k ≤ s → k < l → β.repr (b i k) l = 0) :
    (∀ i, β.repr (b i s) s ≠ 0) ∧ {i | C.v i (β.repr (b i s) s) ≠ 1}.Finite ∧
      subDeg C Λ (Submodule.span K (β '' {k | (k : ℕ) < s + 1})) -
          subDeg C Λ (Submodule.span K (β '' {k | (k : ℕ) < s})) =
        ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (β.repr (b i s) s)) := by
  have hs1 : (s : ℕ) + 1 ≤ n := s.isLt
  have hs0 : (s : ℕ) ≤ n := s.isLt.le
  obtain ⟨ne1, fin1, eq1⟩ := subDeg_step C hΛ β b hb hs1 (fun i k l hk hkl =>
    tri i k l (Fin.le_iff_val_le_val.mpr (by omega)) hkl)
  obtain ⟨ne0, fin0, eq0⟩ := subDeg_step C hΛ β b hb hs0 (fun i k l hk hkl =>
    tri i k l (Fin.le_iff_val_le_val.mpr (by omega)) hkl)
  have hprod : ∀ i, ∏ k : Fin ((s : ℕ) + 1), β.repr (b i (Fin.castLE hs1 k)) (Fin.castLE hs1 k) =
      (∏ k : Fin s, β.repr (b i (Fin.castLE hs0 k)) (Fin.castLE hs0 k)) * β.repr (b i s) s := by
    intro i
    rw [Fin.prod_univ_castSucc]
    have h1 : ∀ k : Fin s, Fin.castLE hs1 (Fin.castSucc k) = Fin.castLE hs0 k := fun k => Fin.ext (by simp)
    have h2 : Fin.castLE hs1 (Fin.last s) = s := Fin.ext (by simp)
    simp only [h1, h2]
  have hd : ∀ i, β.repr (b i s) s ≠ 0 := by
    intro i
    have := ne1 i
    rw [hprod] at this
    exact right_ne_zero_of_mul this
  have hdfin : {i | C.v i (β.repr (b i s) s) ≠ 1}.Finite := by
    apply (fin1.union fin0).subset
    intro i hi
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, hprod, map_mul] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [h2, one_mul] at h1
    exact hi h1
  refine ⟨hd, hdfin, ?_⟩
  rw [eq1, eq0]
  have hlog : ∀ i, (C.w i : ℤ) * WithZero.log (C.v i (∏ k : Fin ((s : ℕ) + 1),
      β.repr (b i (Fin.castLE hs1 k)) (Fin.castLE hs1 k))) =
      (C.w i : ℤ) * WithZero.log (C.v i (∏ k : Fin s, β.repr (b i (Fin.castLE hs0 k)) (Fin.castLE hs0 k))) +
        (C.w i : ℤ) * WithZero.log (C.v i (β.repr (b i s) s)) := by
    intro i
    rw [hprod, map_mul, WithZero.log_mul ((C.v i).ne_zero_iff.mpr (ne0 i)) ((C.v i).ne_zero_iff.mpr (hd i)),
      mul_add]
  simp_rw [hlog]
  rw [finsum_add_distrib, add_sub_cancel_left]
  · apply fin0.subset
    intro i hi h1
    apply hi
    simp [h1]
  · apply hdfin.subset
    intro i hi h1
    apply hi
    simp [h1]
end PositivityTheory.HtPt.Ci
