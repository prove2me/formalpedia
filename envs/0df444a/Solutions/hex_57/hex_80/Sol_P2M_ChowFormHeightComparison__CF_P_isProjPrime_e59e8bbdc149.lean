-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_P_isProjPrime_e59e8bbdc149
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:53.189587+00:00
-- url     : https://prove2.me/submissions/87a1f7f4-e3ef-473a-9c7a-3e311eeb4801

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_5a.hex_28.Thm_P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
import Theorems.hex_5b.hex_14.Thm_P2M_ChowFormHeightComparison__CF_P_exists_mem_fca16b19dbbd
import Theorems.hex_e8.hex_3b.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_one_69b45adf29f3
import Theorems.hex_9d.hex_8d.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_ptIdeal_eq_92d561661b6c
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_8c.hex_b0.Thm_P2M_ChowFormHeightComparison__CF_A_isProjPrime_pr_7253d6fe3e66
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
namespace ChowFormHeightComparison₂.CF.P
theorem _root_.solution (hE : Emb p s) (z : Z) : IsProjPrime (ptIdeal p s z) := by
  obtain ⟨k, hk⟩ := exists_mem hE z
  obtain ⟨t, h⟩ := exists_ch hE k
  rw [h.ptIdeal_eq hE.isLB hk]
  exact isProjPrime_pr (h.one hE.isLB) _
end ChowFormHeightComparison₂.CF.P
