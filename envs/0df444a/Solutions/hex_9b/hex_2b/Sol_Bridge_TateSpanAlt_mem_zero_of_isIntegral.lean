-- Prove2me | solution 1 for Bridge.TateSpanAlt.mem_zero_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:33:37.548993+00:00
-- url     : https://prove2.me/submissions/f2919f40-87c2-4768-9687-f67cf7272554

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
open Reformulated.AutPerF
namespace Bridge.TateSpanAlt
theorem _root_.solution (l : ℕ) [Fact l.Prime] {F B : Type*} [Field F] [CommRing B]
    [Algebra F B] (e : B ≃+* BdR l (Per.OC l))
    (h : ∀ c : F, ∃ y : BdRPlus l (Per.OC l), algebraMap _ _ y = e (algebraMap F B c))
    {x : B} (hx : IsIntegral F x) : e x ∈ BdR.fil l (Per.OC l) 0 := by
  rw [BdR.mem_fil_zero_iff, ← IsIntegrallyClosed.isIntegral_iff]
  obtain ⟨q, hq, h0⟩ := hx
  have hl : q.map (e.toRingHom.comp (algebraMap F B)) ∈
      Polynomial.lifts (algebraMap (BdRPlus l (Per.OC l)) (BdR l (Per.OC l))) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact h _
  obtain ⟨r, hr, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hq.map _)
  refine ⟨r, hm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hr, ← Polynomial.eval₂_eq_eval_map]
  have := Polynomial.hom_eval₂ q (algebraMap F B) e.toRingHom x
  rw [h0, map_zero] at this
  exact this.symm
end Bridge.TateSpanAlt
