-- Prove2me | solution 1 for PositivityTheory.Xgp.c_fm_exists_flags_dualflag.det_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:38:18.10124+00:00
-- url     : https://prove2.me/submissions/450f5e86-8af7-49e7-a92c-28f6e2329910

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
import Theorems.hex_2f.hex_31.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_sum_colFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_dualflag
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}
namespace PositivityTheory.Xgp.c_fm_exists_flags_dualflag
theorem _root_.solution {c : Fin r → M} {F : Matrix (Fin r) (Fin r) G} (h : LinearIndependent G (colFrame c F)) :
    IsUnit F.det := by
  by_contra hd
  have h0 : F.det = 0 := by simpa [isUnit_iff_ne_zero] using hd
  obtain ⟨g, hg, hFg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hg
  funext b
  have hs : ∑ b, g b • colFrame c F b = 0 := by
    rw [sum_colFrame, hFg]
    simp
  exact Fintype.linearIndependent_iff.mp h g hs b
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
