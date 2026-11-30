-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:02:14.539322+00:00
-- url     : https://prove2.me/submissions/a8e3ee0b-198c-4a76-88ad-fed5811cbe07

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_c4.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionStatement
import Definitions.hex_82.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSeventh
import Definitions.hex_ce.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntry
import Definitions.hex_e9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalNormComparison
import Theorems.hex_64.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Orb_upV_scale
import Theorems.hex_ff.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Orb_pRead_scale
import Theorems.hex_42.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_SmallStep_pStep_reads
import Theorems.hex_b8.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_valAt_torus
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_twMinor_scale
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_85.hex_d1.Thm_GlobalTheory_T_blockMap_frame_restriction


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n e : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (keep : Ψ × Fin N → Prop) (Kk : Type) [Fintype Kk] (ιk : Kk → Type) [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)) (F : FrameData ι Ψ N M.Ω M.blk) (kb : Fin Rb.A.n) (V : Set (Fin n → ℂ)) (bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) (r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X) (h : Ψ → Matrix (Fin N) (Fin N) ℂ) (ε : Fin n ⊕ PIdx j keep ≃ Fin e), IsPCtx M Rb keep κ v F kb V bl r h → ∀ z ∈ pO M Rb keep v F kb V r h, ∀ z' ∈ mcPts (mCoordIdeal (y ∘ v)), SameOrbit z' z → z' ∈ pO M Rb keep v F kb V r h ∧ pRho M Rb keep v F kb r h ε z' = pRho M Rb keep v F kb r h ε z := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n e Rb keep Kk _ ιk _ κ v F kb V bl r h ε ctx z hz z' hz' ho
  obtain ⟨hbm, hrange, -, -, hr, -, -⟩ := ctx
  obtain ⟨hzP, hs, hV, hm⟩ := hz
  have hI := GlobalTheory.T.blockMap_frame_restriction K ι Φ y Ψ N j M keep Kk ιk κ v hbm hrange
  have hb := hI.1 z hzP
  have hb' := hI.1 z' hz'
  have hob : SameOrbit (pBase M v z') (pBase M v z) := hI.2 z' z ho
  have hnot : ∀ x : Rb.X, Rb.lift x x ∉ mcPts (⊤ : Ideal (MRing (baseIdx ι M.blk))) := fun x hx => by
    have := hx.2 1 Submodule.mem_top
    simp at this
  have hrr : r (pBase M v z') = r (pBase M v z) :=
    Rb.inj _ _ (hnot _) (orbit_trans (hr _ hb') (orbit_trans hob (orbit_symm (hr _ hb))))
  have hv : ∀ s, valAt M.x s (pBase M v z') = valAt M.x s (pBase M v z) := fun s => by
    obtain ⟨t, ht, et⟩ := hob
    have := StepW.TorusAct.valAt_torus (x := M.x) t ht hb (et ▸ hb') s
    rw [et]
    exact this
  obtain ⟨c, hc, rfl⟩ := ho

  have hkept : ∀ {p : Ψ × Fin N} {k : K}, keep p → M.blk p = some k →
      ∃ t : ℂ, t ≠ 0 ∧ ∀ m : ι k, upV v (fun p => c p.1 * z p) ⟨k, m⟩ = t * upV v z ⟨k, m⟩ := by
    intro p k hp hk
    obtain ⟨k₀, rfl⟩ := (hrange k).2 (Or.inr ⟨p, hp, hk⟩)
    exact ⟨c k₀, hc k₀, upV_scale hbm z c k₀⟩
  refine ⟨⟨hz', ?_, ?_, fun p k hp hk => ?_⟩, ?_⟩
  · rw [hrr]; exact hs
  · rw [hrr]; exact hV
  · obtain ⟨t, ht, hu⟩ := hkept hp hk
    rw [WMan.Orb.twMinor_scale M F hv _ k _ hu]
    exact mul_ne_zero ht (hm p k hp hk)
  · funext i
    unfold pRho
    rcases ε.symm i with l | q
    · show Rb.A.chart kb (r (pBase M v _)) l = Rb.A.chart kb (r (pBase M v z)) l
      rw [hrr]
    · exact pRead_scale M F keep hv h _ _ _ fun k hk =>
        hkept (SmallStep.pStep_reads Ψ N j keep q M.j_le).1 hk
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Orb
