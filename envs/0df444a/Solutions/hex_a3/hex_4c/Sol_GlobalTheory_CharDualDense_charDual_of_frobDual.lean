-- Prove2me | solution 1 for GlobalTheory.CharDualDense.charDual_of_frobDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:30.008763+00:00
-- url     : https://prove2.me/submissions/e364034e-1577-4624-ac0b-d4689494ddd7

import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAndResidualTrivComplexConj
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjDualCharpolyOfSplitFrobeniusDense
import Theorems.hex_b3.hex_25.Thm_GlobalTheory_CharDualDense_t2_O0
import Theorems.hex_f8.hex_2d.Thm_GlobalTheory_CharDualDense_finite_S0_conj
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f0.hex_fc.Thm_GlobalTheory_PrimeToInertia_continuous_Tdual
import Theorems.hex_4d.hex_02.Thm_GlobalTheory_PrimeToInertia_continuous_Tmat
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_PrimeToInertia_continuous_algebraMap_padicInt
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_ResConjTriv_continuous_cConj
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_d9.hex_cc.Thm_GlobalTheory_TypeLeaf_charpoly_eq_of_dense
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharDualDense
namespace GlobalTheory.CharDualDense
theorem _root_.solution : ∀ (D : D7), GlobalTheory.TypeLeaf.FrobDense D → ∀ (i : D.ntw.Tw) (s : D.ntw.Sig i),
    FrobDual i s → CharDual i s := by
  intro D hF i s hFD g g' hg'
  haveI := t2_O0 D.ntw i
  have e : g' = GlobalTheory.TwistDet.cConj D.ntw g := by
    ext x
    rw [hg', GlobalTheory.TwistDet.cConj_apply]
  subst e
  refine GlobalTheory.TypeLeaf.charpoly_eq_of_dense (Gen.GE D.nd) (D.ntw.O0 i) D.R.r
    (fun g => Tdual i s (GlobalTheory.TwistDet.cConj D.ntw g))
    (fun g => ((((eps0 D.ntw i g : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) ^ D.R.t) • Tmat i s g)) _
    (hF _ (finite_S0_conj D.ntw i))
    ((GlobalTheory.PrimeToInertia.continuous_Tdual i s).comp (GlobalTheory.ResConjTriv.continuous_cConj D.ntw)) ?_ ?_ g
  · have h1 : Continuous fun g : Gen.GE D.nd => ((eps0 D.ntw i g : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) :=
      (GlobalTheory.PrimeToInertia.continuous_algebraMap_padicInt _ (D.ntw.twistBaseCoefficientRing_isAdic i) (GlobalTheory.PrimeToInertia.l_mem i)).comp
        (Units.continuous_val.comp (continuous_cycZ D.host.E D.nd.Om (D.ntw.l i)))
    exact (h1.pow _).smul (GlobalTheory.PrimeToInertia.continuous_Tmat i s)
  · rintro σ ⟨w, hwT, hsp, B, hB, hσ⟩
    refine hFD w (fun h => hwT (Or.inl h)) hsp (fun P' hc h => hwT (Or.inr ⟨P', h, hc⟩)) B hB σ _ hσ
      (GlobalTheory.TwistDet.cConj_apply D.ntw σ)
end GlobalTheory.CharDualDense
