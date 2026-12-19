-- Prove2me | solution 2 for CrystallineSemistableComparison.B.P.cp_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:49:38.474922+00:00
-- url     : https://prove2.me/submissions/a01afedc-5a66-4bde-a63a-79e86abb4f81

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_52.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquarePull
import Definitions.hex_e2.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwAcrFromBase
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullFrob
import Definitions.hex_a1.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsPullbackEmptyProductOne
import Definitions.hex_33.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapFactor
import Definitions.hex_c4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCup
import Definitions.hex_46.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHClsEq
import Definitions.hex_df.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMorImg
import Definitions.hex_12.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulFil
import Definitions.hex_02.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCommutesGaloisAction
import Definitions.hex_c8.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiBaseLe
import Definitions.hex_fa.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedHcPullHc
import Definitions.hex_87.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedHcCup
import Definitions.hex_db.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedHcOneH
import Definitions.hex_0d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedCmp
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
import Theorems.hex_5f.hex_8a.Thm_GlobalTheory_CompanionTheory_BetaRed_beta_red
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B.P
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime], ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (k : Bool) {m n : ℕ} (h : n ≤ m) (j : ℕ) (x : Hc F κ k m j), β F κ k n j (redHc F κ k h j x) = (CH.Mor.ofNatTrans (redEl (F.pt κ) h)).pull j (β F κ k m j x) :=
  @GlobalTheory.CompanionTheory.BetaRed.beta_red
end CrystallineSemistableComparison.B.P
