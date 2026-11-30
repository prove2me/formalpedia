-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.exists_Lca_of_plk_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:24.264717+00:00
-- url     : https://prove2.me/submissions/bf1d8a55-21cf-4448-afce-6bb45eb6aa7c

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_0e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFlagPointInOrbitStatement
import Definitions.hex_88.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariantStatement
import Definitions.hex_76.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsUpperOfMinors
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_fa.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointTriangularChangeOrbit
import Definitions.hex_0f.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LowerUnipotentFamilyAnalytic
import Definitions.hex_69.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PlkFlagPt
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticPluckerColumnSwap
import Theorems.hex_21.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_BigCell_exists_upper_of_minors
import Theorems.hex_98.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_LcFam_lc_main
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_bvec_good
import Theorems.hex_3a.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_plk_flagPt
import Theorems.hex_97.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_sameOrbit_flagPt_mul
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_0c.hex_46.Thm_GlobalTheory_T_exists_flag_point_in_orbit
import Theorems.hex_6d.hex_75.Thm_GlobalTheory_T_plucker_nonvanishing_orbit_invariant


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution
    (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type)
    [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d)
    (τ : Ψ) (ca cb : Fin N) (hab : ca < cb) (hblk : (cb : ℕ) < N - j ↔ (ca : ℕ) < N - j) (l : Fin BM.q)
    (x₀ : FA.Re.R.X) (hO : FA.pr (FA.Re.π x₀) ∈ BM.O l)
    (hplk : ∀ p, FC.plk M (BM.F l) (FC.bvec BM l (FA.pr (FA.Re.π x₀))) (FA.Re.R.lift x₀ x₀) p ≠ 0) :
    ∃ (c : FC.CIdx Ψ N j τ ca cb → ℂ) (a : ℂ), SameOrbit (FA.Re.R.lift x₀ x₀)
      (FC.flagPt M (BM.F l) (FC.bvec BM l (FA.pr (FA.Re.π x₀))) (FC.Lca τ ca cb c a)) := by
  have hz : FA.Re.R.lift x₀ x₀ ∈ mcPts (mCoordIdeal y) := FA.Re.R.mem x₀ x₀ (FA.Re.R.mem_U x₀)
  obtain ⟨h, hh, horb⟩ := GlobalTheory.T.exists_flag_point_in_orbit K ι Φ y Ψ N j M n BM l _ hO _ hz (FA.pr_eq x₀)
  obtain ⟨hbm, hbg, -, -⟩ := GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.bvec_good K ι Φ y Ψ N j M n BM l _ hO
  have hmin : ∀ τ' (i : Fin N), IsProperStep N j i →
      minorIJ (h τ') (stepCols N j i) (stepCols N j i) ≠ 0 := by
    intro τ' i hi
    obtain ⟨k, hk⟩ : ∃ k, M.blk (τ', i) = some k :=
      Option.ne_none_iff_exists'.1 fun e => (M.blk_none _).1 e hi
    have h1 := (GlobalTheory.T.plucker_nonvanishing_orbit_invariant K ι Φ y Ψ N j M (BM.F l) _ _ _ (τ', i) horb).1 (hplk (τ', i))
    rwa [GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.plk_flagPt K ι Φ y Ψ N j M (BM.F l) _ h (τ', i) k (BM.isFrame l) hbm hbg
      (fun τ'' => (hh τ'').1) hk] at h1
  choose B hBd hBt hBdet hBL using fun τ' =>
    GlobalTheory.CompanionTheory.Ar.PB.WSq.BigCell.exists_upper_of_minors N j (h τ') M.j_le (hh τ').1 (hh τ').2 (hmin τ')
  obtain ⟨-, -, hlc, -, -⟩ := GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.LcFam.lc_main Ψ N j τ ca cb hab hblk
  have hL : ∀ τ', IsBlockDiag j (h τ' * B τ') ∧ IsLowerUni (h τ' * B τ') := by
    intro τ'
    refine ⟨fun r s hrs => ?_, hBL τ'⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : ((r : ℕ) < N - j ↔ (t : ℕ) < N - j)
    · rw [hBd τ' t s (fun e => hrs (ht.trans e)), mul_zero]
    · rw [(hh τ').1 r t ht, zero_mul]
  obtain ⟨c, a, e⟩ := hlc _ hL
  refine ⟨c, a, ?_⟩
  rw [e]
  exact orbit_trans horb (orbit_symm
    (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.sameOrbit_flagPt_mul K ι Φ y Ψ N j M (BM.F l) _ h B fun τ' => ⟨hBd τ', hBt τ', hBdet τ'⟩))
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
