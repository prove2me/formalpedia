-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma_cond_gen__c88b7fd51c3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:04:18.392369+00:00
-- url     : https://prove2.me/submissions/7251ed4e-48bf-4f5b-9c2f-723e0e99a25e

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_85.hex_74.Thm_Formalism_MainNotions_BridgeLemma_O_scal
import Theorems.hex_7e.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_scal_iff
import Theorems.hex_f4.hex_9c.Thm_P2M_Formalism_MainNotions_BridgeLemma__E_alg_74cdad4e54d7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (c : F) (ν gp ot : ℕ) (hg : ((gp : ℕ) : A.Fp) ≠ 0) (ho : ((ot : ℕ) : A.Fp) ≠ 0)
    (hvo : valuation A.Fp ((ot : ℕ) : A.Fp) = 1) (k : ℕ) (y : E) :
    A.ιE (y * algebraMap F E ((((gp * ot : ℕ)) : F) ^ k * c ^ ν)) ∈ A.O ↔
      algebraMap A.Fp A.Ep (((gp : ℕ) : A.Fp) ^ k) * (algebraMap A.Fp A.Ep ((A.ιF c) ^ ν) * A.ιE y) ∈ A.O := by
  have hgS : A.ιF (((gp * ot : ℕ)) : F) = ((gp : ℕ) : A.Fp) * ((ot : ℕ) : A.Fp) := by
    rw [map_natCast]; push_cast; rfl
  rw [map_mul, ιE_alg, map_mul, map_pow, map_pow, hgS, mul_comm, map_mul, mul_assoc]
  refine scal_iff A (A.O : Set A.Ep) (O_scal A) _ _ (pow_ne_zero _ (mul_ne_zero hg ho)) (pow_ne_zero _ hg) ?_ _
  rw [map_pow, map_pow, map_mul, hvo, mul_one]
end Formalism.MainNotions.BridgeLemma
