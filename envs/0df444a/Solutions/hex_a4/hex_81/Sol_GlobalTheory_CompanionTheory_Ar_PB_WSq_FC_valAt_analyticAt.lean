-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.valAt_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:11.945293+00:00
-- url     : https://prove2.me/submissions/95ccc43a-7deb-4cf3-a2ba-13c118001856

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_da.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicComposition
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_bvec_good
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution {M : FlagModel y Ψ N j} {n : ℕ} (BM : BaseMetric M n) (l : Fin BM.q) {e : ℕ}
    {V : Set (Fin e → ℂ)} {bp : (Fin e → ℂ) → BM.Rb.X} (hV : IsOpen V) (hO : ∀ u ∈ V, bp u ∈ BM.O l)
    {u₀ : Fin e → ℂ} (hu : u₀ ∈ V) (hw : ∀ q, AnalyticAt ℂ (fun u => FC.bvec BM l (bp u) q) u₀) {s : M.Ω}
    (hs : RegAt M.x (mCoordIdeal (FC.bvec BM l (bp u₀))) s) :
    AnalyticAt ℂ (fun u => valAt M.x s (FC.bvec BM l (bp u))) u₀ := by
  obtain ⟨d, g, h, hg, hh, hQ, eq⟩ := hs
  have hE : ∀ (z : (Σ k, baseIdx ι M.blk k) → ℂ) (f : MRing (baseIdx ι M.blk)),
      eval z (map (Int.castRingHom ℂ) f) = aeval z f := fun z f => by
    rw [aeval_def, algebraMap_int_eq, ← eval_map]
  have aG : AnalyticAt ℂ (fun u => aeval (FC.bvec BM l (bp u)) g) u₀ := AnalyticAt.aeval_mvPolynomial hw g
  have aH : AnalyticAt ℂ (fun u => aeval (FC.bvec BM l (bp u)) h) u₀ := AnalyticAt.aeval_mvPolynomial hw h
  have h0 : aeval (FC.bvec BM l (bp u₀)) h ≠ 0 := fun e0 => hQ (mem_mCoordIdeal_of_aeval_eq_zero _ hh e0)
  refine (aG.div aH h0).congr ?_
  filter_upwards [hV.mem_nhds hu, aH.continuousAt.eventually_ne h0] with u hu' hne
  have hz := (bvec_good K ι Φ y Ψ N j M n BM l _ (hO u hu')).1
  have h1 : eval (FC.bvec BM l (bp u)) (map (Int.castRingHom ℂ) h) ≠ 0 := by rwa [hE]
  have h2 : aeval M.x h ≠ 0 := fun e0 => h1 (hz.2 h (mem_mCoordIdeal_of_aeval_eq_zero M.x hh e0))
  have hv : IsValueAt M.x s (FC.bvec BM l (bp u))
      (eval (FC.bvec BM l (bp u)) (map (Int.castRingHom ℂ) g) / eval (FC.bvec BM l (bp u)) (map (Int.castRingHom ℂ) h)) :=
    ⟨d, g, h, hg, hh, h2, eq, h1, rfl⟩
  rw [valAt_eq hz hv, hE, hE]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
