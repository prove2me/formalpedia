-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.aToU1_s_eq_mk_oC_of_theta0_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:49:50.714589+00:00
-- url     : https://prove2.me/submissions/31530b21-6e19-4cc2-8219-a35b1924ebd6

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_19.hex_c2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_eq
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution (A : PAlg l) (x : Ob l) (y : OC l)
    (h : theta0 l (WittVector.teichmuller l x) - y ∈ Ideal.span {(l : OC l)}) :
    A.aToU1 (A.s x) = Ideal.Quotient.mk _ (A.oC y) := by
  have e1 : A.sharp (A.s x) = A.oC (theta0 l (WittVector.teichmuller l x)) := by
    rw [oC_theta0, sW, WittVector.map_teichmuller]
    rfl
  rw [sharpMap_eq, e1, Ideal.Quotient.eq, ← map_sub, pow_one]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h
  rw [hc, map_mul, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
end GlobalTheory.CompanionTheory.TowerEx
