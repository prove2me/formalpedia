-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.change_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:06:30.212387+00:00
-- url     : https://prove2.me/submissions/8cd00839-041c-4039-a315-3f74291a968f

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_76.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_detFac_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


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
theorem _root_.solution {F F' : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) (hF' : M.IsFrame F') {p : Ψ × Fin N}
    (hp : M.blk p = none) :
    detFac j p.2 ((F.T p.1)⁻¹ * F'.T p.1) * (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k') * F.υ p =
      (∏ k', M.x ⟨k', F'.c k'⟩ ^ M.b p k') * F'.υ p := by
  have hu : IsUnit (F.T p.1).det := (hF.1 p.1).2.isUnit
  set R := (F.T p.1)⁻¹ * F'.T p.1 with hR
  have bR : IsBlockDiag j R := ((hF.1 p.1).1.inv hu).mul (hF'.1 p.1).1
  have eT : F'.T p.1 = F.T p.1 * R := by rw [hR, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have e1 := hF.2.2.2 p hp
  have e2 := hF'.2.2.2 p hp
  rw [eT, detFac_mul _ bR] at e2
  linear_combination e2 - detFac j p.2 R * e1
end PositivityTheory.Xgp.c_bm_exists_hom
