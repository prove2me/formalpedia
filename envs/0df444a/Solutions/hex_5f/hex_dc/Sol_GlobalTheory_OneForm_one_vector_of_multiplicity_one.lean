-- Prove2me | solution 1 for GlobalTheory.OneForm.one_vector_of_multiplicity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:42.731459+00:00
-- url     : https://prove2.me/submissions/9448701f-64bb-423c-a7f3-10ecaf0a3173

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_89.hex_21.Thm_GlobalTheory_CuspidalIdempotentCharacters_eps_eq_lvlIdem
import Theorems.hex_bf.hex_40.Thm_GlobalTheory_CuspidalIdempotentCharacters_finrank_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m}
namespace GlobalTheory.OneForm
theorem _root_.solution {X : Finset (G → K)} {P : Subgroup G} {ψ : P →* Kˣ} (Tg : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K G)
    (hch : ∀ χ ∈ X, ∃ i, χ = fun g => LinearMap.trace K (Tg.W i) (Tg.tau i g))
    (hM : Formalism.MainNotions.PrimeDegreeVariant.M1 Tg ⟨P, ψ⟩) : OneVector X P ψ := by
  classical
  intro χ hχ
  obtain ⟨i, rfl⟩ := hch χ hχ
  have h := hM i
  unfold Formalism.MainNotions.PrimeDegreeVariant.nS at h
  rw [GlobalTheory.CuspidalIdempotentCharacters.eps_eq_lvlIdem] at h
  exact (GlobalTheory.CuspidalIdempotentCharacters.finrank_eq_one_iff (Tg.tau i) P ψ).1 h
end GlobalTheory.OneForm
