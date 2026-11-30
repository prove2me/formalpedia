-- Prove2me | solution 1 for GlobalTheory.BKLatticeCochain.inv_smul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:06.382562+00:00
-- url     : https://prove2.me/submissions/1672aff7-39b4-4fc4-bbfc-f9c2e98aa716

import Mathlib
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BKLatticeCochain
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions TensorProduct Matrix
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] {r : ℕ}
namespace GlobalTheory.BKLatticeCochain
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] (hinj : Function.Injective (algebraMap O LL))
    {ϖ : O} (hϖ : Irreducible ϖ) (u : Fin r → O) :
    (algebraMap O LL ϖ)⁻¹ • incl LL u ∈ LinearMap.range (incl (O := O) LL) ↔
      ∀ a, u a ∈ IsLocalRing.maximalIdeal O := by
  have h0 : algebraMap O LL ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (h.trans (map_zero _).symm))
  rw [mem_range_incl, hϖ.maximalIdeal_eq]
  refine forall_congr' fun a => ?_
  rw [Ideal.mem_span_singleton', Pi.smul_apply, incl_apply, smul_eq_mul]
  refine exists_congr fun o => ?_
  rw [eq_inv_mul_iff_mul_eq₀ h0, ← map_mul, hinj.eq_iff, mul_comm]
end GlobalTheory.BKLatticeCochain
