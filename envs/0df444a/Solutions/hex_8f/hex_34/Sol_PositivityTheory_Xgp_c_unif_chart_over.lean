-- Prove2me | solution 1 for PositivityTheory.Xgp.c_unif.chart_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:44:52.595375+00:00
-- url     : https://prove2.me/submissions/833ea54a-b837-41a9-9221-8d5c330fd1c9

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_6b.hex_b8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticAtDetFac
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_NotMemOfEqTop
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijectiveStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_5f.hex_50.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCUnif
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_holoOn_comp
import Theorems.hex_8c.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_ImgBase_sameOrbit_basePart
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_symm
import Theorems.hex_40.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d1.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_sameOrbit_basePart
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_09.hex_c6.Thm_GlobalTheory_T_flag_analytic_projection_bijective
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_T_isClosed_section_boundary
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_c8.hex_72.Thm_PositivityTheory_Xgp_c_unif_exists_holo_flags
import Theorems.hex_17.hex_1e.Thm_PositivityTheory_Xgp_c_unif_exists_inv
import Theorems.hex_56.hex_d4.Thm_PositivityTheory_Xgp_c_unif_flag_immersion
import Theorems.hex_f3.hex_58.Thm_PositivityTheory_Xgp_c_unif_holoOn_comp
import Theorems.hex_50.hex_a8.Thm_PositivityTheory_Xgp_c_unif_holoOn_mono
import Theorems.hex_cf.hex_f8.Thm_PositivityTheory_Xgp_c_unif_holoOn_mul
import Theorems.hex_1d.hex_98.Thm_PositivityTheory_Xgp_c_unif_period_chart
import Theorems.hex_70.hex_09.Thm_ReciprocityTheory_AnForm_M_holoOn_mono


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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_unif
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
namespace PositivityTheory.Xgp.c_unif
theorem _root_.solution (FA : FlagAn BM d) (x : FA.S.X) {l : Fin BM.q} (hl : FA.pr x ∈ BM.O l \ bdry BM.s)
    {Vb : Set BM.Rb.X} {Pi : Ψ → BM.Rb.X → Matrix (Fin N) (Fin N) ℂ} (hVb : FA.pr x ∈ Vb)
    (hPi : IsPeriodOn BM.Rb.A j Vb Pi (BM.G l)) :
    ∃ V g, IsPeriodChart (FA.S.comap some).A j (FA.S.comap some).potH x V g ∧
      ((∀ k, FA.pr x ∈ (BM.Rb.A.chart k).source → ∀ v : Fin n → ℂ,
        (∀ τ (a b : Fin N), N - j ≤ (a : ℕ) → (b : ℕ) < N - j → ((Pi τ (FA.pr x))⁻¹ * Matrix.of fun a b =>
          fderiv ℂ (fun w => Pi τ ((BM.Rb.A.chart k).symm w) a b) (BM.Rb.A.chart k (FA.pr x)) v) a b = 0) → v = 0) →
        IsFlagImmersionAt (FA.S.comap some).A g x) := by
  have hb := GlobalTheory.T.flag_analytic_projection_bijective K ι Φ y Ψ N j M n d BM FA
  have hd := FA.Re.degree
  rw [FA.deg_one, FA.br_empty] at hd
  obtain ⟨σ, h1, h2, hσ, hinj⟩ := exists_inv FA.S.A FA.Re.R.A FA.Re.π FA.Re.holo hd hb
  have hcl : IsClosed (bdry BM.s) := GlobalTheory.T.isClosed_section_boundary n _ BM.Rb.A BM.L BM.s BM.sec
  have hW : IsOpen (σ ⁻¹' FA.Re.R.U (σ x) ∩ FA.pr ⁻¹' ((BM.O l \ bdry BM.s) ∩ Vb)) :=
    ((FA.Re.R.isOpen_U _).preimage hσ.1).inter ((((BM.O_open l).sdiff hcl).inter hPi.1).preimage FA.pr_holo.1)
  have hcomp : ∀ x', σ x' ∈ FA.Re.R.U (σ x) → SameOrbit (FA.Re.R.lift (σ x) (σ x')) (FA.Re.R.lift (σ x') (σ x')) :=
    fun x' h => FA.Re.R.compat _ _ _ ⟨h, FA.Re.R.mem_U _⟩
  obtain ⟨W, hWo, hxW, hsub, h₀, L, hh₀, hL, hLb, ho⟩ := exists_holo_flags BM FA.pr_holo hW
    (z := fun x' => FA.Re.R.lift (σ x) (σ x'))
    (fun q => holoOn_mono (holoOn_comp hσ (FA.Re.R.holo (σ x) q)) Set.inter_subset_left)
    (fun x' h => FA.Re.R.mem _ _ h.1)
    (fun x' h => orbit_trans (Fib.sameOrbit_basePart M.blk (hcomp x' h.1)) (by
      have := FA.pr_eq (σ x')
      rwa [h1] at this))
    (l := l) (fun x' h => h.2.1.1) (x₀ := x) ⟨FA.Re.R.mem_U _, hl, hVb⟩
  obtain ⟨V, hV⟩ := period_chart FA hb.2 hPi hWo hxW (fun x' h => (hsub h).2) (H := fun τ x' => h₀ τ * L τ x')
    (fun τ => holoOn_mul (fun _ _ _ => analyticOnNhd_const) (hL τ))
    (fun τ x' _ => ⟨(hh₀ τ).1.mul (hLb τ x').1, by
      rw [Matrix.det_mul, (hLb τ x').2.det, mul_one]; exact (hh₀ τ).2⟩)
    (fun x' h x₀ e => by
      have e' : x₀ = σ x' := by rw [← e, h2]
      rw [e']
      exact orbit_trans (orbit_symm (hcomp x' (hsub h).1)) (ho x' h))
  exact ⟨V, _, hV, fun himm => flag_immersion FA hσ hinj hPi hWo hxW hl.1 hVb hh₀ hL hLb ho himm⟩
end PositivityTheory.Xgp.c_unif
