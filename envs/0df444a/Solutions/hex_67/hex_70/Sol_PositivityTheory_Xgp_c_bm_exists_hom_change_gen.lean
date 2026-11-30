-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.change_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:44:58.292482+00:00
-- url     : https://prove2.me/submissions/a0421430-dda1-43a1-b4b0-7a0367d3e6da

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_76.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_detFac_mul
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_e1.hex_1e.Thm_PositivityTheory_Xgp_c_bm_exists_hom_exists_selector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution {F F' : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) (hF' : M.IsFrame F') {p : Ψ × Fin N} {k : K}
    (hp : M.blk p = some k) (m : ι k) {I' : Finset (Fin N)} (hI : IsStepRows N j p.2 I') :
    detFac j p.2 ((F.T p.1)⁻¹ * F'.T p.1) * (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k') *
      ∑ I, F.u ⟨k, m⟩ I * minorIJ ((F.T p.1)⁻¹ * F'.T p.1) I I' =
      (∏ k', M.x ⟨k', F'.c k'⟩ ^ M.b p k') * F'.u ⟨k, m⟩ I' := by
  obtain ⟨h, bh, hh⟩ := exists_selector M.Ω M.j_le p.2 hI
  have hu : IsUnit (F.T p.1).det := (hF.1 p.1).2.isUnit
  set R := (F.T p.1)⁻¹ * F'.T p.1 with hR
  have bR : IsBlockDiag j R := ((hF.1 p.1).1.inv hu).mul (hF'.1 p.1).1
  have eT : F'.T p.1 = F.T p.1 * R := by rw [hR, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have e1 := hF.2.1 p k hp m (R * h) (bR.mul bh)
  have e2 := hF'.2.1 p k hp m h bh
  have e3 : ∀ I, minorIJ (R * h) I (stepCols N j p.2) = minorIJ R I I' := fun I => by
    rw [minorIJ_mul]; simp [hh]
  simp only [e3] at e1
  rw [eT, detFac_mul _ bR, Matrix.mul_assoc] at e2
  simp only [hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e2
  linear_combination e2 - detFac j p.2 R * e1
end PositivityTheory.Xgp.c_bm_exists_hom
