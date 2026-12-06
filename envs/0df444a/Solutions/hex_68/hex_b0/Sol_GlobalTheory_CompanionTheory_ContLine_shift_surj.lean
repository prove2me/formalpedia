-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContLine.shift_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:16.71352+00:00
-- url     : https://prove2.me/submissions/5aaae6c5-b42f-4d75-aeea-f37bc57b6d27

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_1f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparationStatement
import Definitions.hex_96.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalPropertyStatement
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_13.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrToContInjective
import Theorems.hex_0a.hex_ab.Thm_GlobalTheory_CompanionTheory_ContLine_acr_ev_shift
import Theorems.hex_28.hex_1e.Thm_GlobalTheory_CompanionTheory_ContLine_map_mem_map
import Theorems.hex_a2.hex_59.Thm_GlobalTheory_CompanionTheory_PadicShift_exists_primitive
import Theorems.hex_ea.hex_58.Thm_GlobalTheory_T_continuous_functions_period_ring_separation
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContLine
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContLine
theorem _root_.solution (A : PAlg l) (n : ℕ) (𝔞 : Ideal ((base l).Acr n)) {x : (A.cont ℤ_[l]).Acr n}
    (hx : x ∈ 𝔞.map (mapAcr (A.cont ℤ_[l]).fromBase n)) :
    ∃ y ∈ 𝔞.map (mapAcr (A.cont ℤ_[l]).fromBase n), mapAcr (contShift A) n y - y = x := by
  obtain ⟨hlc, hinj, hex⟩ := GlobalTheory.T.continuous_functions_period_ring_separation A n
  let f : ℤ_[l] → ↥(𝔞.map (mapAcr A.fromBase n)) := fun z =>
    ⟨mapAcr (A.evCont z) n x, map_mem_map _ n 𝔞 hx⟩
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun z => ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (hlc x) z] with w hw
    exact Subtype.ext hw
  have hN : ∀ a : ↥(𝔞.map (mapAcr A.fromBase n)), l ^ n • a = 0 := fun a => Subtype.ext (by
    change l ^ n • (a.1 : A.Acr n) = 0
    rw [nsmul_eq_mul, Nat.cast_pow, A.pow_l_acr n, zero_mul])
  obtain ⟨y, hy, hd⟩ := GlobalTheory.CompanionTheory.PadicShift.exists_primitive l n hN f hf
  obtain ⟨w, hw, hwz⟩ := hex 𝔞 (fun z => (y z).1) (hy.comp _) fun z => (y z).2
  refine ⟨w, hw, ?_⟩
  rw [← sub_eq_zero]
  refine hinj _ fun z => ?_
  rw [map_sub, map_sub, acr_ev_shift, hwz, hwz, sub_eq_zero]
  exact congrArg Subtype.val (hd z)
end GlobalTheory.CompanionTheory.ContLine
