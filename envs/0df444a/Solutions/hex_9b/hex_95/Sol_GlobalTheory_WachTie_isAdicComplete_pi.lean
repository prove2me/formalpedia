-- Prove2me | solution 1 for GlobalTheory.WachTie.isAdicComplete_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:54.080987+00:00
-- url     : https://prove2.me/submissions/2b620840-0bed-4b7b-9efe-f39f2bda6807

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedRootSubOnePow
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfAlgHomEqMul
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueAlgHomOfPadicLocalization
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapPadicIntFinExtInjective
import Definitions.hex_e2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardTorsionMulFinrank
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_85.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordInjectiveRangeMem
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixGamma
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_2e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearMatrixComm
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr
open GlobalTheory GlobalTheory.WachTie
namespace GlobalTheory.WachTie
theorem _root_.solution {ι E : Type} [CommRing E] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : E)}) E] :
    IsAdicComplete (Ideal.span {(p : ι → E)}) (ι → E) := by
  have key : ∀ {B : Type} [CommRing B] (k : ℕ) (x y : B),
      x ≡ y [SMOD (Ideal.span {(p : B)}) ^ k • (⊤ : Submodule B B)] ↔ (p : B) ^ k ∣ x - y := by
    intro B _ k x y
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top,
      Ideal.mem_span_singleton]
  have pi : ∀ (k : ℕ) (x : ι → E), (p : ι → E) ^ k ∣ x ↔ ∀ i, (p : E) ^ k ∣ x i := by
    intro k x
    rw [pi_dvd_iff]; rfl
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · funext i
    refine IsHausdorff.haus' (I := Ideal.span {(p : E)}) (x i) fun k => ?_
    rw [key]; exact (pi k _).1 ((key k _ _).1 (hx k)) i
  · have : ∀ i, ∃ L : E, ∀ k, f k i ≡ L [SMOD (Ideal.span {(p : E)}) ^ k • (⊤ : Submodule E E)] :=
      fun i => IsPrecomplete.prec' (fun k => f k i) fun {m k} h => by
        rw [key]; exact (pi m _).1 ((key m _ _).1 (hf h)) i
    choose L hL using this
    exact ⟨L, fun k => (key k _ _).2 ((pi k _).2 fun i => (key k _ _).1 (hL i k))⟩
end GlobalTheory.WachTie
