-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CountClosedComm.cptPart_le_powRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:39.837465+00:00
-- url     : https://prove2.me/submissions/48a9c02a-9e1e-4512-b23b-6fafe17d5b09

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_73.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaC
import Definitions.hex_45.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompact
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_CompanionTheory_CountClosedComm_exists_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CountClosedComm
namespace GlobalTheory.CompanionTheory.CountClosedComm
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T L : Subgroup G) (hcomm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hLo : IsOpen (L : Set G)) :
    cptPart T ≤ powRad T (T ⊓ L) hcomm := by
  rw [cptPart, Subgroup.closure_le]
  rintro t ⟨ht, hc⟩
  obtain ⟨k, hk, hkL⟩ := exists_pow_mem L hLo t hc
  exact ⟨ht, k, hk, T.pow_mem ht k, hkL⟩
end GlobalTheory.CompanionTheory.CountClosedComm
