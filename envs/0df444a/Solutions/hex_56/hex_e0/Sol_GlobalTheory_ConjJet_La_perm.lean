-- Prove2me | solution 1 for GlobalTheory.ConjJet.La_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:06.164549+00:00
-- url     : https://prove2.me/submissions/fea5a235-f082-4375-8f29-fc44f07b28d4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjJet
variable {D : D7} {T T' : Tor D} {N N' : ℕ} {π : Equiv.Perm D.what₂.Tau}
namespace GlobalTheory.ConjJet
theorem _root_.solution (hL : T'.abelian₂ = T.abelian₂) (hE : ∀ τ x, T'.emb τ x = T.emb (π τ) x) (L L')
    (x : VC D N N') : perm D N N' π x ∈ La D T' L L' ↔ x ∈ La D T L L' := by
  have h : La D T' L L' = (La D T L L').map (perm D N N' π).toAddMonoidHom := by
    unfold La
    rw [AddMonoidHom.map_closure, hL]
    congr 1
    have hv : ∀ (w : ℂ) (A : Matrix (Fin N') (Fin N) D.host.E),
        (perm D N N' π).toAddMonoidHom (w • embV D T A) = w • embV D T' A := by
      intro w A
      funext τ i j
      change w * T.emb (π τ) (A i j) = w * T'.emb τ (A i j)
      rw [hE]
    ext z
    constructor
    · rintro ⟨w, hw, A, hA, rfl⟩
      exact ⟨_, ⟨w, hw, A, hA, rfl⟩, hv w A⟩
    · rintro ⟨_, ⟨w, hw, A, hA, rfl⟩, rfl⟩
      exact ⟨w, hw, A, hA, hv w A⟩
  rw [h]
  exact AddSubgroup.mem_map_iff_mem (f := (perm D N N' π).toAddMonoidHom) (perm D N N' π).injective
end GlobalTheory.ConjJet
