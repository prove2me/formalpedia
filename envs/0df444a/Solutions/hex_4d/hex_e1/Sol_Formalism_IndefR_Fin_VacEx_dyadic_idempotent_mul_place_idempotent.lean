-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.dyadic_idempotent_mul_place_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:59:55.946969+00:00
-- url     : https://prove2.me/submissions/dbd84889-f350-4dbf-8649-3b10077bffb1

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_5b.hex_19.Thm_Formalism_IndefR_Fin_VacEx_eDy_of_not
import Theorems.hex_1a.hex_bb.Thm_Formalism_IndefR_Fin_VacEx_eDy_mul_eps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (hdy : DyadIdem D) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
    (hε : IsPlaceIdem D v ε) : e2 D * algebraMap (AF D.host.F) (AE D) ε = eDy v := by
  unfold e2
  rw [Finset.sum_mul]
  by_cases h : (2 : 𝓞 D.host.F) ∈ v.asIdeal
  · rw [Finset.sum_eq_single v]
    · rw [eDy_mul_eps hdy v hε, if_pos rfl]
    · intro b _ hb; rw [eDy_mul_eps hdy b hε, if_neg hb]
    · intro hv; exact absurd ((Set.Finite.mem_toFinset (dyad_finite D)).2 h) hv
  · rw [eDy_of_not v h]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [eDy_mul_eps hdy b hε, if_neg]
    rintro rfl
    exact h ((Set.Finite.mem_toFinset (dyad_finite D)).1 hb)
end Formalism.IndefR.Fin.VacEx
