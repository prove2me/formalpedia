-- Prove2me | solution 1 for UpperTheory.GalN.RelW.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:34.50892+00:00
-- url     : https://prove2.me/submissions/fa9dba13-ca17-424a-ac1a-d5de39ad8a8d

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace RelW
theorem _root_.solution {w : PlE H} {x y x' y' : A.LP w} (h : RelW N A x y) (h' : RelW N A x' y') :
    RelW N A (A.lpSum x x') (A.lpSum y y') := by
  refine ⟨by rw [A.lpDim_sum, A.lpDim_sum, h.dim, h'.dim],
    fun σ hσ => by rw [A.inePol_sum, A.inePol_sum, h.ine σ hσ, h'.ine σ hσ],
    fun k => by rw [h.n0 ((A.monomial_sum_iff _ _).1 k).1, h'.n0 ((A.monomial_sum_iff _ _).1 k).2], fun u c t γ hγ hm hs => ?_⟩
  rw [A.lpSum_assoc] at hm hs
  have s1 := h.spl _ c t γ hγ hm hs
  have e : A.lpSum x (A.lpSum y' u) = A.lpSum y' (A.lpSum x u) := by
    rw [← A.lpSum_assoc, A.lpSum_comm x y', A.lpSum_assoc]
  have hm' : (A.inePol (A.lpSum y' (A.lpSum x u)) γ).rootMultiplicity (c γ) ≤ t := by
    rw [← e, A.inePol_sum, h.ine γ hγ, ← A.inePol_sum]; exact hm
  have s2 := h'.spl _ c t γ hγ hm' (e ▸ s1)
  rwa [← A.lpSum_assoc, A.lpSum_comm x' x] at s2
end RelW
end UpperTheory.GalN
