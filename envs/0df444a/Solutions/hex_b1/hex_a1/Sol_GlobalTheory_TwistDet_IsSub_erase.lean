-- Prove2me | solution 1 for GlobalTheory.TwistDet.IsSub.erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:00.930217+00:00
-- url     : https://prove2.me/submissions/4505490d-d2f6-4299-b340-142ced14d211

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Theorems.hex_56.hex_38.Thm_GlobalTheory_TwistDet_isConjPl_unique
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_TwistDet_over_symm
import Theorems.hex_16.hex_98.Thm_GlobalTheory_TwistDet_over_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
open Classical
namespace GlobalTheory.TwistDet
namespace IsSub
theorem _root_.solution {ι : Type} {P : ι → PlE D.host} {J : Finset ι} {Q : Finset (PlE D.host)} {q : ι} (hq : q ∉ J)
    (h : IsSub P (insert q J) Q) (hP : ∀ q q', Over (P q) (P q') → q = q') {v v' : PlE D.host} (hv : Over (P q) v)
    (hc : IsConjPl D.host v v') : IsSub P J ((Q.erase v).erase v') := by
  intro w
  rw [Finset.mem_erase, Finset.mem_erase, h]
  constructor
  · rintro ⟨h1, h2, q', hq', ho⟩
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · rcases over_trans (over_symm hv) ho with e | e
      exacts [absurd e h2, absurd (isConjPl_unique e hc) h1]
    · exact ⟨q', hq', ho⟩
  · rintro ⟨q', hq', ho⟩
    have hn : ¬ Over (P q) w := fun h' => hq (hP _ _ (over_trans h' (over_symm ho)) ▸ hq')
    exact ⟨fun e => hn (e ▸ over_trans hv (Or.inr hc)), fun e => hn (e ▸ hv), q', Finset.mem_insert_of_mem hq', ho⟩
end IsSub
end GlobalTheory.TwistDet
