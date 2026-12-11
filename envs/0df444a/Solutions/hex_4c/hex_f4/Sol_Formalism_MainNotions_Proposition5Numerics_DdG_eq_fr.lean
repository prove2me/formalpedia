-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.eq_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:21.63116+00:00
-- url     : https://prove2.me/submissions/25e1907c-9132-4afb-927b-7857f63e5319

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution (hgap : ∀ j : ℤ, ∀ i, ∀ x : ℤ, i + 1 < r → Fr.fr j i < x → x < Fr.fr j (i + 1) → posOf n' x ∉ Fr.TT)
    (hr : 1 ≤ r) (a x : ℤ) (h0 : Fr.fr a 0 ≤ x) (h1 : x ≤ Fr.fr a (r - 1)) (hx : posOf n' x ∈ Fr.TT) :
    ∃ i, i < r ∧ x = Fr.fr a i := by
  classical
  let S := (Finset.range r).filter (fun i => Fr.fr a i ≤ x)
  have h0S : (0 : ℕ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  obtain ⟨i, hiS, himax⟩ : ∃ i ∈ S, ∀ k ∈ S, k ≤ i :=
    ⟨S.max' hne, S.max'_mem hne, fun k hk => S.le_max' k hk⟩
  have hir : i < r := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
  have hix : Fr.fr a i ≤ x := (Finset.mem_filter.mp hiS).2
  by_cases hlast : i + 1 < r
  · have hnot : ¬ (Fr.fr a (i + 1) ≤ x) := by
      intro hle
      have hmem : i + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hle⟩
      have := himax _ hmem
      omega
    push_neg at hnot
    rcases lt_or_eq_of_le hix with hlt | heq
    · exact absurd hx (hgap a i x hlast hlt hnot)
    · exact ⟨i, hir, heq.symm⟩
  · have hi1 : i = r - 1 := by omega
    refine ⟨i, hir, le_antisymm ?_ hix⟩
    rw [hi1]
    exact h1
end Formalism.MainNotions.Proposition5Numerics.DdG
