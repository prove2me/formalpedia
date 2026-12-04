-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DescTest.desc_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:34:00.142491+00:00
-- url     : https://prove2.me/submissions/e38bc817-f67a-428f-8cd0-01f2bd43fbf4

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Definitions.hex_3e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CompanionTheory_DescTest_desc_step
import Theorems.hex_fa.hex_87.Thm_GlobalTheory_CompanionTheory_DescTest_fv_inj
import Theorems.hex_97.hex_b4.Thm_GlobalTheory_CompanionTheory_DescTest_fv_add
import Theorems.hex_aa.hex_5d.Thm_GlobalTheory_CompanionTheory_DescTest_fv_smul
import Theorems.hex_4d.hex_d0.Thm_GlobalTheory_CompanionTheory_DescTest_fv_map
import Theorems.hex_fe.hex_cc.Thm_GlobalTheory_CompanionTheory_DescTest_v_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
universe w v u t
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DescTest
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
namespace GlobalTheory.CompanionTheory.DescTest
theorem _root_.solution (ε : Eps l) (k : Bool) (n : ℕ) (ρ : ℕ → ℕ) (hρ : Slow ρ) (hk : k = false ∨ ρ = 0) (r : ℕ)
    (s : Acris l) (h : CrystallineSemistableComparison.D.Des (FilF l n (ρ r)) s) :
    Desc s (((flt F κ ε k n ρ hρ).comap (gE F κ k n)).S r).fn (jE (F.pt κ)) :=
  desc_step (fun A : PAlg l => A.IsTest) (F.pt κ) ((base l).cris n) (gE F κ k n) (FilF l n (ρ r)) ρ hρ ε.μ
    (ε.μ_mem k (base l) n) r (fun T x => fv x)
    (fun T x y => fv_add x y)
    (fun T a x => (fv_smul a x).trans (congrArg (· * fv x) (mapAcr_cris T.1.fromBase n a).symm))
    (fun T x y h => fv_inj h)
    (fun T y => v_mem F κ k n ρ hk r T y)
    (fun f x => fv_map f.1 x) s h
end GlobalTheory.CompanionTheory.DescTest
