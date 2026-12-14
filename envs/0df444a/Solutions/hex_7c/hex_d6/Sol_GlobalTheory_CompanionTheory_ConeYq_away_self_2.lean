-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ConeYq.away_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:55:40.133489+00:00
-- url     : https://prove2.me/submissions/d0b2ef6b-20b6-4883-bced-db5f294d1cb5

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c3.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeYq
theorem solution {K : Type} [Field K] {N e : ℕ} {a : MvPolynomial (Fin (N + 1)) K}
    (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e)
    (ha1 : a ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (1 • e)) :
    HomogeneousLocalization.Away.mk _ ha 1 a ha1 = 1 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
