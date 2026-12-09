-- Prove2me | solution 1 for RamanujanPetersson.CP4.exists_frobLift_and_trace_frob_H2c_sub_H1c_eq_card_points
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:26:40.255114+00:00
-- url     : https://prove2.me/submissions/82139e1c-e915-4744-b255-2d48e1097b31

import Mathlib
import Definitions.hex_1a.hex_ab.Def_RPLib_F2_008
import Definitions.hex_52.hex_cc.Def_RPLib_F2_086
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.GalCover RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer
  RamanujanPetersson.CP4a

open RamanujanPetersson in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (hk : constField Fq F = ⊥) (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq) :
    (∃ φ : Pi1 (Rfin Fq F) F, IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ) ∧
    ∀ φ : Pi1 (Rfin Fq F) F, IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ →
      ∀ m : ℕ, 1 ≤ m → ∀ (L : Type) [Field L] [Algebra Fq L] [Finite L], Module.finrank Fq L = m →
      LinearMap.trace (ZMod (l ^ n))
          (curveH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) (l ^ n)))
          (geomFrobH2c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) (l ^ n)) φ ^ m) -
        LinearMap.trace (ZMod (l ^ n))
          (curveH1c (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) (l ^ n)) (bdryInf Fq F))
          (frobH1c (triv F (maxUnram (Rfin Fq F) F) (l ^ n)) (pi1geo (Rfin Fq F) F (Fintype.card Fq))
            (bdryInf Fq F).inertia φ⁻¹ (trueTau (bdryInf Fq F) φ⁻¹) (trueH (bdryInf Fq F) φ⁻¹)
            (trueCompat (bdryInf Fq F) φ⁻¹) ^ m) =
        (Nat.card (Rfin Fq F →ₐ[Fq] L) : ZMod (l ^ n)) := by
  classical
  obtain ⟨e, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (ringChar Fq).Prime := ⟨hp⟩
  haveI : CharP F (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Fq F).injective (ringChar Fq)
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI : Fintype (BdryS (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F)) :=
    @Fintype.ofFinite _ (RamanujanPetersson.CP4a.finite_bdryS hq e.pos)
  refine ⟨RamanujanPetersson.CP4a.exists_frobLift hk hq e.pos, fun φ hφ m hm L _ _ _ hL => ?_⟩
  exact RamanujanPetersson.CP4.lefschetz_point_count hk hq e.pos l n hn rfl hlq φ hφ m hm L hL
