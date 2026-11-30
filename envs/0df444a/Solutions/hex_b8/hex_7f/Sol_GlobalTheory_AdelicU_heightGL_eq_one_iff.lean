-- Prove2me | solution 1 for GlobalTheory.AdelicU.heightGL_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:58.421907+00:00
-- url     : https://prove2.me/submissions/10a481be-ccf6-4afa-a69b-c33c349f44fb

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.AdelicU
theorem _root_.solution {g : GL n (AF F ⊗[F] E)} : heightGL F g = 1 ↔
    (∀ w, htInf F w (bc (compInf F E w) g) = 1) ∧ ∀ v, htFin F v (bc (compFin F E v) g) = 1 := by
  have hfin := finite_mulSupport_htFin F g
  have hA : ∀ w ∈ (Finset.univ : Finset (InfinitePlace F)), 1 ≤ htInf F w (bc (compInf F E w) g) :=
    fun w _ => one_le_htOf _ _
  have hB : ∀ v ∈ hfin.toFinset, 1 ≤ htFin F v (bc (compFin F E v) g) := fun v _ => one_le_htOf _ _
  rw [heightGL, finprod_eq_prod _ hfin, mul_eq_one_iff_of_one_le (Finset.one_le_prod' hA) (Finset.one_le_prod' hB),
    Finset.prod_eq_one_iff_of_one_le' hA, Finset.prod_eq_one_iff_of_one_le' hB]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w => h1 w (Finset.mem_univ _), fun v => ?_⟩
    by_contra hv
    exact hv (h2 v (hfin.mem_toFinset.2 hv))
  · rintro ⟨h1, h2⟩
    exact ⟨fun w _ => h1 w, fun v _ => h2 v⟩
end GlobalTheory.AdelicU
