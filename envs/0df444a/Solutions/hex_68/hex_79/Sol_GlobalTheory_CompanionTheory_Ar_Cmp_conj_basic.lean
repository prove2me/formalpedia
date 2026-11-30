-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.conj_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:38.476793+00:00
-- url     : https://prove2.me/submissions/1327f8a2-ca4e-4fbd-80d3-5e47c934e06a

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c7.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexConjugationHermCompat
import Theorems.hex_40.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_evC_conjPt
import Theorems.hex_7f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_conjPt_mem_mcPts_iff
import Theorems.hex_56.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_conjLine_smooth
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_logNorm_conjLine
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_conjLine_tensor
import Theorems.hex_01.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_conjLine_conjLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace GlobalTheory.CompanionTheory.Ar.Cmp
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], (∀ (P : Ideal (MRing ι)) z, conjPt z ∈ mcPts P ↔ z ∈ mcPts P) ∧ (∀ (z : (Σ k, ι k) → ℂ) f, evC (conjPt z) f = starRingEnd ℂ (evC z f)) ∧ (∀ A : HermLine ι, IsSmoothHerm A → IsSmoothHerm (conjLine A)) ∧ (∀ (A : HermLine ι) s z, logNorm (conjLine A) s z = logNorm A s (conjPt z)) ∧ (∀ A B : HermLine ι, conjLine (A.tensor B) = (conjLine A).tensor (conjLine B)) ∧ ∀ A : HermLine ι, conjLine (conjLine A) = A :=
  fun _ _ _ _ => ⟨conjPt_mem_mcPts_iff, evC_conjPt, conjLine_smooth, logNorm_conjLine, conjLine_tensor, conjLine_conjLine⟩
end GlobalTheory.CompanionTheory.Ar.Cmp
