-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.regAt_minorIJ_valAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:40.672901+00:00
-- url     : https://prove2.me/submissions/4eb5174a-8d7b-47c0-9103-af78778cafb9

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_a6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorOfRegularMatrixValue
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_71.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_minorIJ_map
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (x : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) (N : ℕ) (A : Matrix (Fin N) (Fin N) Ω), z ∈ mcPts (mCoordIdeal x) → (∀ a b, RegAt x (mCoordIdeal z) (A a b)) → ∀ I J : Finset (Fin N), RegAt x (mCoordIdeal z) (minorIJ A I J) ∧ valAt x (minorIJ A I J) z = minorIJ (Matrix.of fun a b => valAt x (A a b) z) I J := by
  intro K _ ι _ Ω _ x z N A hz hA I J
  let A' : Matrix (Fin N) (Fin N) (GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.regRing x z) :=
    Matrix.of fun a b => ⟨A a b, hA a b⟩
  have hAA : A = A'.map (GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.regRing x z).subtype := by
    ext a b
    rfl
  have h1 : minorIJ A I J = ((minorIJ A' I J : GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.regRing x z) : Ω) := by
    rw [hAA, GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.minorIJ_map]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (minorIJ A' I J).2
  · rw [h1]
    have h2 : valAt x ((minorIJ A' I J : GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.regRing x z) : Ω) z =
        GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.regVal x hz (minorIJ A' I J) := rfl
    rw [h2, ← GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.minorIJ_map]
    congr 1
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph
