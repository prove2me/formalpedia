-- Prove2me | solution 1 for UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas.exists_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:30:02.135959+00:00
-- url     : https://prove2.me/submissions/56634a1e-e094-40d1-8fd3-ae5ae273813b

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootLog
open Ideal Reformulated.AutPerF
open UnitOfRootLog.Bridge UnitOfRootLog.Bridge.CrisLoc UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    ∃ y : ℕ → AcrisZero p R, ∀ n,
      (p : AcrisZero p R) ^ n * ((algebraMap (Ainf p R) (AcrisZero p R) u - 1) * y n) =
        algebraMap (Ainf p R) (AcrisZero p R) u ^ p ^ (n + 1) - 1 ∧
      (p : AcrisZero p R) ^ n ∣ y (n + 1) - y n := by
  generalize hw : algebraMap (Ainf p R) (AcrisZero p R) u = w
  have hs : ∀ (n : ℕ) (y : AcrisZero p R),
      (p : AcrisZero p R) ^ n * ((w - 1) * y) = w ^ p ^ (n + 1) - 1 →
      ∃ y', (p : AcrisZero p R) ^ (n + 1) * ((w - 1) * y') = w ^ p ^ (n + 1 + 1) - 1 ∧
        (p : AcrisZero p R) ^ n ∣ y' - y := by
    intro n y h
    obtain ⟨l, hl, -⟩ := Acris.exists_quot u hu (n + 1)
    rw [hw] at hl
    have := step p n (w - 1) y _ h ⟨l, hl.symm⟩
    rwa [← pow_mul, ← pow_succ p (n + 1)] at this
  choose! f hf using hs
  let y : ℕ → AcrisZero p R := fun n =>
    Nat.rec (∑ i ∈ Finset.range p, w ^ i) (fun n y => f n y) n
  have hy : ∀ n, (p : AcrisZero p R) ^ n * ((w - 1) * y n) = w ^ p ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero =>
      change _ * (_ * ∑ i ∈ Finset.range p, w ^ i) = _
      rw [pow_zero, one_mul, zero_add, pow_one, mul_comm, geom_sum_mul]
    | succ n ih => exact (hf n _ ih).1
  exact ⟨y, fun n => ⟨hy n, (hf n _ (hy n)).2⟩⟩
end UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
