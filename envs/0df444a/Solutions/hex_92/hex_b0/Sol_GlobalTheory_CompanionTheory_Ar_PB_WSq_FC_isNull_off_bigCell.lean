-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.isNull_off_bigCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:20:56.42539+00:00
-- url     : https://prove2.me/submissions/ef2ed57a-530e-4f8a-9001-615a3e925996

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_af.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsNullOfLocallyInZeros
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjection
import Definitions.hex_f4.hex_a4.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HomogeneousLiftHolomorphicOnSnd
import Definitions.hex_a2.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricPullbackFamily
import Theorems.hex_29.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_section_eq_zero_iff
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_a0.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_PB_NullLocal_isNull_of_locally_in_zeros
import Theorems.hex_77.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SncPull_holoOn_comp_pr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_bvec_good
import Theorems.hex_96.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_plk_ne_zero_iff_of_sameOrbit
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_59.hex_03.Thm_GlobalTheory_T_base_chart_holomorphic_composition
import Theorems.hex_6f.hex_3d.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_HoloOn_mul__28453790b1f6
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n : ℕ) (BM : BaseMetric M n) (e : ℕ) (X' : Type) [TopologicalSpace X'] (A' : FinHolAtlas e X') (U' : X' → Set X') (lf : X' → X' → (Σ k, ι k) → ℂ) (pr' : X' → BM.Rb.X) (l : Fin BM.q), HoloMap A' BM.Rb.A pr' → (∀ x, IsOpen (U' x)) → (∀ x, x ∈ U' x) → (∀ x p, A'.HoloOn (U' x) (fun y => lf x y p)) → (∀ x, ∀ y ∈ U' x, SameOrbit (lf x y) (lf y y)) → (∀ x, pr' x ∈ BM.O l → ∀ V, IsOpen V → x ∈ V → ∃ x' ∈ V, pr' x' ∈ BM.O l \ bdry BM.s ∧ ∀ p, FC.plk M (BM.F l) (FC.bvec BM l (pr' x')) (lf x' x') p ≠ 0) → IsNull A' {x | pr' x ∈ BM.O l ∧ (pr' x ∈ bdry BM.s ∨ ∃ p, FC.plk M (BM.F l) (FC.bvec BM l (pr' x)) (lf x x) p = 0)} := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n BM e X' _ A' U' lf pr' l hpr hUo hUm hlf hor hden
  have hsec := BM.sec

  let f : X' → X' → ℂ := fun x w => BM.s (pr' x) (pr' w) *
    ∏ p : Ψ × Fin N, FC.plk M (BM.F l) (FC.bvec BM l (pr' w)) (lf x w) p
  let Wd : X' → Set X' := fun x => U' x ∩ pr' ⁻¹' (BM.O l ∩ BM.L.U (pr' x))
  have hWo : ∀ x, IsOpen (Wd x) := fun x =>
    (hUo x).inter (((BM.O_open l).inter (BM.L.isOpen_U _)).preimage hpr.1)

  have hne : ∀ x, ∀ w ∈ Wd x, pr' w ∉ bdry BM.s →
      (∀ p, FC.plk M (BM.F l) (FC.bvec BM l (pr' w)) (lf w w) p ≠ 0) → f x w ≠ 0 := by
    intro x w hw hb hp
    refine mul_ne_zero (fun h0 => hb ((section_eq_zero_iff hsec hw.2.2).1 h0)) ?_
    refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
    exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.plk_ne_zero_iff_of_sameOrbit K ι Φ y Ψ N j M (BM.F l) _ _ _ p (hor x w hw.1)).2 (hp p)

  have hholo : ∀ x, A'.HoloOn (Wd x) (f x) := by
    intro x
    have h1 : A'.HoloOn (Wd x) fun w => BM.s (pr' x) (pr' w) :=
      fun c => (GlobalTheory.CompanionTheory.Ar.PB.SncPull.holoOn_comp_pr hpr (hsec.1 (pr' x)) c).mono
        fun t ht => ⟨ht.1, ht.2.2.2⟩
    have h2 : ∀ p : Ψ × Fin N, A'.HoloOn (Wd x) fun w =>
        FC.plk M (BM.F l) (FC.bvec BM l (pr' w)) (lf x w) p := by
      intro p c
      have hV : IsOpen ((A'.chart c).target ∩ (A'.chart c).symm ⁻¹' Wd x) :=
        (A'.chart c).isOpen_inter_preimage_symm (hWo x)
      have hval := GlobalTheory.T.base_chart_holomorphic_composition K ι Φ y Ψ N j M n BM l e _ (pr' ∘ (A'.chart c).symm) hV
        (hpr.1.comp_continuousOn ((A'.chart c).continuousOn_symm.mono fun t ht => ht.1))
        (fun k => (hpr.2 c k).mono fun t ht => ⟨ht.1.1, ht.2⟩)
        (fun t ht => ht.2.2.1)
      have hreg : ∀ (q : Σ k, ι k) (I : Finset (Fin N)), ∀ b ∈ BM.O l,
          RegAt M.x (mCoordIdeal (FC.bvec BM l b)) ((BM.F l).u' I q) := fun q I b hb =>
        (((GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.bvec_good K ι Φ y Ψ N j M n BM l b hb).2.1).2.1 q I).2
      unfold FC.plk
      rcases hb : M.blk p with _ | k
      · simpa [Function.comp_def] using analyticOnNhd_const
      · simp only [Option.elim]
        have : ∀ m : ι k, AnalyticOnNhd ℂ (fun t => valAt M.x ((BM.F l).u' (stepCols N j p.2) ⟨k, m⟩)
            (FC.bvec BM l ((pr' ∘ (A'.chart c).symm) t)) * lf x ((A'.chart c).symm t) ⟨k, m⟩)
            ((A'.chart c).target ∩ (A'.chart c).symm ⁻¹' Wd x) := fun m =>
          (hval.2 _ (hreg _ _)).mul (((hlf x ⟨k, m⟩) c).mono fun t ht => ⟨ht.1, ht.2.1⟩)
        intro t ht
        have := Finset.analyticAt_fun_sum Finset.univ fun m _ => this m t ht
        exact this
    refine FinHolAtlas.HoloOn.mul' h1 ?_
    intro c t ht
    exact Finset.analyticAt_fun_prod Finset.univ fun p _ => h2 p c t ht
  refine GlobalTheory.CompanionTheory.Ar.PB.NullLocal.isNull_of_locally_in_zeros e X' A' _ fun x hx => ⟨Wd x, f x, hWo x, ⟨hUm x, hx.1, BM.L.mem_U _⟩, hholo x, ?_, ?_⟩
  · rintro w ⟨hw, hwO, hwZ⟩
    rcases hwZ with hb | ⟨p, hp⟩
    · exact mul_eq_zero_of_left ((section_eq_zero_iff hsec hw.2.2).2 hb) _
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p) ?_)
      by_contra h0
      exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.plk_ne_zero_iff_of_sameOrbit K ι Φ y Ψ N j M (BM.F l) _ _ _ p (hor x w hw.1)).1 h0 hp
  · rintro V hV ⟨x₁, hx₁⟩ hVW
    obtain ⟨x', hx'V, hx'b, hx'p⟩ := hden x₁ (hVW hx₁).2.1 V hV hx₁
    exact ⟨x', hx'V, hne x x' (hVW hx'V) hx'b.2 hx'p⟩
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
