-- Prove2me | solution 1 for GlobalTheory.RegType.isCuspOf_of_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:45:52.851918+00:00
-- url     : https://prove2.me/submissions/0e54cbb6-0db6-44af-a240-c7dbcf9b77b0

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfIsSubquotient
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_44.hex_6e.Thm_GlobalTheory_SerSys_Bridge_hasLabel_of_isCuspOf
import Theorems.hex_08.hex_55.Thm_GlobalTheory_SerSys_Bridge_tr_eSerC_eq
import Theorems.hex_05.hex_ec.Thm_GlobalTheory_SerSys_Bridge_trace_alg
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegType
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.RegType
theorem _root_.solution (L : LabelDatum g) (h5 : 5 ≤ g) (hA : AllLab L) {d : ℕ} (τ : FDRep ℂ (Gn g d))
    (hc : IsCusp τ.character) (f : (ZMod g)[X])
    (he : Representation.asAlgebraHom τ.ρ ((sysOf L h5 hA).e d f) = 1) : IsCuspOf L f τ.character := by
  obtain ⟨P, hP⟩ := hA d _ hc
  have : f = P := by
    by_contra hne
    obtain ⟨h1, h2⟩ := Bridge.tr_eSerC_eq L hP.2.1.2.1 (Bridge.hasLabel_of_isCuspOf L hP)
    rw [← Bridge.trace_alg] at h1
    have h0 : Representation.asAlgebraHom τ.ρ ((sysOf L h5 hA).e d P) = 0 := by
      rw [← one_mul (Representation.asAlgebraHom τ.ρ _), ← he, ← map_mul, (sysOf L h5 hA).orth _ _ _ hne, map_zero]
    exact h2 (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))
  exact this ▸ hP
end GlobalTheory.RegType
