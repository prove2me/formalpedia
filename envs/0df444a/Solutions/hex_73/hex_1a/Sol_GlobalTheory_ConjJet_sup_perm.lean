-- Prove2me | solution 1 for GlobalTheory.ConjJet.sup_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:02:13.924339+00:00
-- url     : https://prove2.me/submissions/24d8d99f-0587-4179-acdb-d15d9e19191c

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
import Theorems.hex_95.hex_4c.Thm_GlobalTheory_ConjJet_Hf_perm
import Theorems.hex_5c.hex_5c.Thm_GlobalTheory_ConjJet_U_perm
import Theorems.hex_46.hex_64.Thm_GlobalTheory_ConjJet_Th_perm
import Theorems.hex_9f.hex_87.Thm_GlobalTheory_ConjJet_normSq_perm
import Theorems.hex_89.hex_fb.Thm_GlobalTheory_ConjJet_discrete_of_int
import Theorems.hex_65.hex_c9.Thm_GlobalTheory_ConjJet_area_pos
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_d6.hex_c2.Thm_GlobalTheory_ThetaSupPair_area_pos
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_ThetaSupPair_sup_translate_le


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
namespace GlobalTheory.ConjJet
theorem _root_.solution (D : D7) (hg : admG1 D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ)
    (T : Tor D) (π : Equiv.Perm D.what₂.Tau) (hL : T.abelian₂ = lamOf D cc δ)
    (hE : ∀ τ x, T.emb τ x = embT D (π τ) x) (N N' : ℕ) (L L') (h1 : SD D L) (h2 : SD D L')
    (G : VC D N N' → ℂ) (hG : G ∈ Th D T L L') (y z : VC D N N') :
    ‖U D T y G z‖ ^ 2 ≤ 3 * (2 * ((fF D * N * N' : ℕ) : ℝ) * D.host.rdE + 1) ^ (fF D * N * N') *
      normSq D T (La D T L L') G * Real.exp (Real.pi * (Hf D T z z).re) := by
  have hL' : T.abelian₂ = (tor0 D cc δ).abelian₂ := hL
  have hE' : ∀ τ x, T.emb τ x = (tor0 D cc δ).emb (π τ) x := hE
  haveI : DiscreteTopology (La D (tor0 D cc δ) L L' : AddSubgroup (VC D N N')) :=
    discrete_of_int D (tor0 D cc δ) _ (area_pos D hg cc δ hc) D.host.hyp.2.1.pos
      (GlobalTheory.ThetaLine.theta_line D hg cc δ hc N N' _ (Or.inr ⟨L, L', h1, h2, rfl⟩)).2.2.2.2.2.2
  obtain ⟨y, rfl⟩ := (perm D N N' π).surjective y
  obtain ⟨z, rfl⟩ := (perm D N N' π).surjective z
  rw [U_perm hL', Hf_perm hL', normSq_perm hL' hE' L L' G hG]
  exact GlobalTheory.ThetaSupPair.sup_translate_le D hg cc δ hc N N' L L' h1 h2 _ (Th_perm hL' hE' L L' G hG) y z
end GlobalTheory.ConjJet
