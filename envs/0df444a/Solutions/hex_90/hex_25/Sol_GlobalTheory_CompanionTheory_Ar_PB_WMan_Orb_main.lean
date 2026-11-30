-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:39:06.666375+00:00
-- url     : https://prove2.me/submissions/67dcba75-9199-4c1f-9ed6-b3d24857313e

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_82.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSeventh
import Theorems.hex_0b.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_baseOf_mem
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_twMinor_scale
import Theorems.hex_20.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_lowRead_scale
import Theorems.hex_b8.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_valAt_torus
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_10.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__ne_cee9c8bea7a8
import Theorems.hex_fd.hex_c7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__self_3dfec9f712a6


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N) (F : FrameData ι Ψ N M.Ω M.blk) (kb : Fin Rb.A.n) (V : Set (Fin n → ℂ)) (bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) (r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X) (h : Ψ → Matrix (Fin N) (Fin N) ℂ) (ε : Fin n ⊕ LowIdx Ψ N j ⊕ Unit ≃ Fin (d + 2)), IsWCtx M Rb τ a b k₀ ca cb d F kb V bl r h → ∀ z ∈ wO M Rb τ a k₀ ca cb F kb V r h, ∀ z' ∈ mcPts (wP M τ a k₀ ca cb), SameOrbit z' z → z' ∈ wO M Rb τ a k₀ ca cb F kb V r h ∧ wRho M Rb τ k₀ ca cb F kb r h ε z' = wRho M Rb τ k₀ ca cb F kb r h ε z := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d Rb τ a b k₀ ca cb F kb V bl r h ε ctx z hz z' hz' ho
  obtain ⟨-, -, -, -, -, -, -, -, hr, -, -⟩ := ctx
  obtain ⟨hzP, hs, hV, hm₁, hm₂⟩ := hz
  obtain ⟨c, hc, rfl⟩ := ho
  set z' : (Σ o : Option K, ι (o.getD k₀)) → ℂ := fun p => c p.1 * z p with hz'def
  have hb := baseOf_mem M hzP
  have hb' := baseOf_mem M hz'
  have eb : baseOf M k₀ z' = fun q => c (some q.1.1) * baseOf M k₀ z q := rfl
  have hob : SameOrbit (baseOf M k₀ z') (baseOf M k₀ z) := ⟨fun k => c (some k.1), fun k => hc _, eb⟩
  have hnot : ∀ x : Rb.X, Rb.lift x x ∉ mcPts (⊤ : Ideal (MRing (baseIdx ι M.blk))) := fun x hx => by
    have := hx.2 1 Submodule.mem_top
    simp at this
  have hrr : r (baseOf M k₀ z') = r (baseOf M k₀ z) :=
    Rb.inj _ _ (hnot _) (orbit_trans (hr _ hb') (orbit_trans hob (orbit_symm (hr _ hb))))
  have hv : ∀ s, valAt M.x s (baseOf M k₀ z') = valAt M.x s (baseOf M k₀ z) := fun s => by
    have := StepW.TorusAct.valAt_torus (x := M.x) (fun k => c (some k.1)) (fun k => hc _) hb (eb ▸ hb') s
    rw [eb]
    exact this
  have h₁ : ∀ k (m : ι k), fstPt k₀ z' ⟨k, m⟩ = c (some k) * fstPt k₀ z ⟨k, m⟩ := fun _ _ => rfl
  let c₂ : K → ℂ := fun k => if k = k₀ then c none else c (some k)
  have hc₂ : ∀ k, c₂ k ≠ 0 := fun k => by
    simp only [c₂]
    split_ifs
    exacts [hc _, hc _]
  have h₂ : ∀ k (m : ι k), sndPt k₀ z' ⟨k, m⟩ = c₂ k * sndPt k₀ z ⟨k, m⟩ := fun k m => by
    by_cases hk : k = k₀
    · subst hk
      simp only [sndPt, Function.comp, v₁_self, c₂, if_true, hz'def]
    · simp only [sndPt, Function.comp, v₁_ne (p := ⟨k, m⟩) hk, c₂, if_neg hk, hz'def]
  refine ⟨?_, ?_⟩
  · show z' ∈ mcPts _ ∧ _
    refine ⟨hz', ?_, ?_, fun p k hp => ?_, ?_⟩
    · rw [hrr]; exact hs
    · rw [hrr]; exact hV
    · rw [twMinor_scale M F hv _ k _ (h₁ k)]
      exact mul_ne_zero (hc _) (hm₁ p k hp)
    · rw [twMinor_scale M F hv _ k₀ _ (h₂ k₀)]
      exact mul_ne_zero (hc₂ _) hm₂
  · funext i
    unfold wRho
    rcases ε.symm i with l | q | u
    · show Rb.A.chart kb (r (baseOf M k₀ z')) l = Rb.A.chart kb (r (baseOf M k₀ z)) l
      rw [hrr]
    · exact lowRead_scale M F hv h (fun k => hc (some k)) h₁ _ _ _
    · show lowRead M F _ h (sndPt k₀ z') τ cb ca - lowRead M F _ h (fstPt k₀ z') τ cb ca = _ - _
      rw [lowRead_scale M F hv h hc₂ h₂, lowRead_scale M F hv h (fun k => hc (some k)) h₁]
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Orb
