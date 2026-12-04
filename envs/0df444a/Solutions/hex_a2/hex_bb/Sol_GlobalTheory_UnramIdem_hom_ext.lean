-- Prove2me | solution 1 for GlobalTheory.UnramIdem.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:23:59.395874+00:00
-- url     : https://prove2.me/submissions/637bc265-e04c-4909-b000-63589ba227bb

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_8d.hex_7b.Thm_GlobalTheory_UnramIdem_aeval_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {O ι : Type} [CommRing O] [Fintype ι]
namespace GlobalTheory.UnramIdem
theorem _root_.solution {R : Type} [Semiring R] [Algebra O R] {a : ι → O}
    (h : ∀ i j, i ≠ j → IsUnit (a i - a j)) (f f' : (ι → O) →ₐ[O] R) (e : f a = f' a) : f = f' := by
  ext1 x
  obtain ⟨p, rfl⟩ := aeval_surjective h x
  rw [← aeval_algHom_apply, ← aeval_algHom_apply, e]
end GlobalTheory.UnramIdem
