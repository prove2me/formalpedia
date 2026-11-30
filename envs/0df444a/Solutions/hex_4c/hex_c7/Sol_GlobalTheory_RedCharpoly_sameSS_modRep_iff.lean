-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.sameSS_modRep_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:33.604644+00:00
-- url     : https://prove2.me/submissions/9f798ad0-2554-49bb-852b-c9e7c79fd873

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_04.hex_f4.Thm_GlobalTheory_RedCharpoly_sameSS_iff_map_charpoly
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_RedCharpoly_equivQuotTensor_modRep
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
namespace GlobalTheory.RedCharpoly
theorem _root_.solution {O G M M' : Type} [CommRing O] [Nontrivial O] [Group G] [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] [AddCommGroup M'] [Module O M'] [Module.Free O M'] [Module.Finite O M']
    (π : Representation O G M) (π' : Representation O G M') (c : O) (hc : (Ideal.span {c}).IsMaximal) :
    SameSS (modRep π c) (modRep π' c) ↔
      ∀ g j, c ∣ (LinearMap.charpoly (π g) - LinearMap.charpoly (π' g)).coeff j := by
  letI := Ideal.Quotient.field (Ideal.span {c})
  refine (sameSS_iff_map_charpoly (k := O ⧸ Ideal.span {c}) Ideal.Quotient.mk_surjective π π' _ _
    (QuotSMulTop.equivQuotTensor c M) (QuotSMulTop.equivQuotTensor c M') (equivQuotTensor_modRep π c)
    (equivQuotTensor_modRep π' c)).trans ?_
  refine forall_congr' fun g => ?_
  rw [← sub_eq_zero, ← Polynomial.map_sub, Polynomial.ext_iff]
  refine forall_congr' fun j => ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← Ideal.mem_span_singleton]
  exact Ideal.Quotient.eq_zero_iff_mem
end GlobalTheory.RedCharpoly
