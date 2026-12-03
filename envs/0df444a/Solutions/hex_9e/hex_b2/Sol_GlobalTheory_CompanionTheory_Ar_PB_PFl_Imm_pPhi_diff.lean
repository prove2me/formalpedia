-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm.pPhi_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:34.444373+00:00
-- url     : https://prove2.me/submissions/8f8fe41d-40ff-41ed-8815-34f263cc79d3

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpenStatement
import Definitions.hex_b8.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrabilityStatement
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntryStatement
import Definitions.hex_2b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwapStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
import Theorems.hex_63.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Imm_pB_diff
import Theorems.hex_10.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Imm_pH_diff
import Theorems.hex_6e.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_flagZ_diff
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
open GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
variable {M : FlagModel y Ψ N j} {n e : ℕ} {Rb : AnLogRes (mCoordIdeal M.x) ⊤ n} {keep : Ψ × Fin N → Prop}
  {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} {F : FrameData ι Ψ N M.Ω M.blk} {kb : Fin Rb.A.n}
  {V : Set (Fin n → ℂ)} {bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ}
  {r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X} {h : Ψ → Matrix (Fin N) (Fin N) ℂ}
  {ε : Fin n ⊕ PIdx j keep ≃ Fin e}
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
theorem _root_.solution (hb : IsBaseChart M Rb F kb V bl) {w : Fin e → ℂ} (hw : w ∈ pD ε V) (q : Σ k, ιk k) :
    DifferentiableAt ℂ (fun w' => pPhi M F keep v bl h ε w' q) w := by
  have hz : ∀ q, DifferentiableAt ℂ (fun w' => bl (pB ε w') q) w := fun q =>
    DifferentiableAt.comp (g := fun u => bl u q) w (hb.2.2.1 q _ hw).differentiableAt (pB_diff w)
  have hv' : ∀ q I, DifferentiableAt ℂ (fun w' => valAt M.x (F.u q I) (bl (pB ε w'))) w := fun q I =>
    DifferentiableAt.comp (g := fun u => valAt M.x (F.u q I) (bl u)) w (hb.2.2.2.1 q I _ hw).differentiableAt
      (pB_diff w)
  exact flagZ_diff M F hz hv' (H := fun w' τ' => pH keep h ε τ' w') (fun τ' a b => pH_diff τ' a b w) (v q)
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
