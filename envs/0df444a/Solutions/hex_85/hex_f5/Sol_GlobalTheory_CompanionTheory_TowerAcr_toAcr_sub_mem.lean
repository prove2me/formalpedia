-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerAcr.toAcr_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:27:55.505033+00:00
-- url     : https://prove2.me/submissions/8de71a06-e383-4ef9-a871-d6ee0e71ebc5

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_T_period_ring_base_change_from_universal
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr
namespace GlobalTheory.CompanionTheory.TowerAcr
theorem _root_.solution {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ) (w : Ainf l) :
    A.toAcr n (A.sW w) - A.toAcr n (WittVector.teichmuller l (A.s (w.coeff 0))) ∈ A.PFil n := by
  rcases subsingleton_or_nontrivial A.A with hA | hA
  · have hs : A.sW w = WittVector.teichmuller l (A.s (w.coeff 0)) :=
      WittVector.ext fun i => Subsingleton.elim _ _
    rw [hs, sub_self]
    exact Ideal.zero_mem _
  · have hl0 : ((l : ℕ) : A.A) = 0 := by
      rw [← map_natCast A.s l, CharP.cast_eq_zero, map_zero]
    haveI : CharP A.A l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).mpr hl0
    obtain ⟨π, hπ, -, -, -⟩ := (GlobalTheory.T.period_ring_base_change_from_universal A n).1
    have hlP : ((l : ℕ) : A.Acr n) ∈ A.PFil n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast π l, hl0, map_zero]
    obtain ⟨y, hy⟩ : ∃ y : WittVector l A.A, y = A.sW w - WittVector.teichmuller l (A.s (w.coeff 0)) :=
      ⟨_, rfl⟩
    have hx0 : (A.sW w).coeff 0 = A.s (w.coeff 0) := WittVector.map_coeff A.s w 0
    have hy0 : y.coeff 0 = 0 := by
      have h1 : WittVector.constantCoeff y = y.coeff 0 := rfl
      rw [← h1, hy, map_sub]
      show (A.sW w).coeff 0 - (WittVector.teichmuller l (A.s (w.coeff 0))).coeff 0 = 0
      rw [hx0, WittVector.teichmuller_coeff_zero, sub_self]
    have hV : WittVector.verschiebung (y.shift 1) = y := by
      have h : WittVector.verschiebung (y.shift 1) = y.shift 0 :=
        WittVector.verschiebung_shift y 0 (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0
          exact hy0)
      rw [h]
      ext i
      simp [WittVector.shift_coeff]
    obtain ⟨u, hu⟩ := (WittVector.frobenius_bijective l A.A).2 (y.shift 1)
    have hyu : y = u * (l : WittVector l A.A) := by
      rw [← hV, ← hu, WittVector.verschiebung_frobenius]
    rw [← map_sub, ← hy, hyu, map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ hlP
end GlobalTheory.CompanionTheory.TowerAcr
