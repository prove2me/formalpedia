-- Prove2me | solution 1 for GlobalTheory.NormSum.exists_rep_trivial_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:31:21.167935+00:00
-- url     : https://prove2.me/submissions/e2cf9e76-d0a0-43f6-84c9-383e38693f8e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Theorems.hex_14.hex_7b.Thm_GlobalTheory_NormSum_RepAt_zero_at
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_NormSum_RepAt_exists_rat
import Theorems.hex_0d.hex_55.Thm_GlobalTheory_NormSum_RepAt_exists_int
import Theorems.hex_f3.hex_fb.Thm_GlobalTheory_NormSum_RepAt_exists_place
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_33.hex_a4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_conj_ne
import Theorems.hex_c3.hex_4d.Thm_GlobalTheory_NormSum_PtsMem_exists_isRat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory.NormSum.RepAt GlobalTheory.NormSum.PtsMem
namespace GlobalTheory.NormSum
theorem _root_.solution : ∀ D : D7, oddRep D := by
  intro D N p hp g
  obtain ⟨v, hv, hw⟩ := exists_place p hp
  have hcc : ∀ x, D.host.conj (D.host.conj x) = x := fun x =>
    D.host.φ₀.injective (by
      have h1 := D.host.conjE_apply D.host.φ₀ (D.host.conj x)
      have h2 := D.host.conjE_apply D.host.φ₀ x
      exact h1.trans (by rw [show D.host.φ₀ (D.host.conj x) = _ from h2, Complex.conj_conj]))
  obtain ⟨γ, hγ, hi⟩ := exists_rat (F := ℚ) (D.host.conj : D.host.E →ₐ[ℚ] D.host.E) hcc
    (Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.conj_ne D) v p hp.pos hv _ ((mem_GA D _).1 g.2)
  obtain ⟨γA, hγA⟩ := exists_isRat D γ hγ
  obtain ⟨k, hk, hint, htriv⟩ := exists_int (F := ℚ) (D.host.conj : D.host.E →ₐ[ℚ] D.host.E) v
    ((γA * g : GA D N) : GL (Fin N) (AE D)) (γA * g).2
    (Units.inv_eq_of_mul_eq_one_left ((mem_GA D _).1 (γA * g).2))
    (fun i j => by
      rw [Subgroup.coe_mul, Units.val_mul, show ((γA : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) = _ from hγA]
      exact hi i j)
  refine ⟨γA, ⟨k, hk⟩, γ, hγA, hint, fun i j l => ?_⟩
  have := zero_at (F := ℚ) v p hp hw
    ((((γA * g : GA D N) : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) i j -
      (1 : Matrix (Fin N) (Fin N) (AE D)) i j) l
  rw [← htriv i j] at this
  exact this
end GlobalTheory.NormSum
