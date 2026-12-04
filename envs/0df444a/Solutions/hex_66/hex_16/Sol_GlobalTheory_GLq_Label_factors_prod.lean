-- Prove2me | solution 1 for GlobalTheory.GLq.Label.factors_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:16:03.80332+00:00
-- url     : https://prove2.me/submissions/7d324385-0d66-4d6d-8375-0ea93af312d8

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_2b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLnStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_b8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZeroStatement
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackeyStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Label
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.Label
theorem _root_.solution (L : LabelDatum g) (Q : List ((ZMod g)[X] × Pc g))
    (hQ : ∀ p ∈ Q, IsCuspOf L p.1 p.2.2) :
    ((Q.map Prod.fst : List _) : Multiset _) =
      UniqueFactorizationMonoid.normalizedFactors (Q.map Prod.fst).prod := by
  have hirr : ∀ a ∈ ((Q.map Prod.fst : List (ZMod g)[X]) : Multiset (ZMod g)[X]), Irreducible a ∧ a.Monic := by
    intro a ha
    rw [Multiset.mem_coe, List.mem_map] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact ⟨(hQ p hp).1.2.1, (hQ p hp).1.1⟩
  rw [← Multiset.prod_coe, UniqueFactorizationMonoid.normalizedFactors_prod_eq _ (fun a ha => (hirr a ha).1)]
  conv_lhs => rw [← Multiset.map_id' ((Q.map Prod.fst : List (ZMod g)[X]) : Multiset (ZMod g)[X])]
  exact Multiset.map_congr rfl (fun a ha => ((hirr a ha).2.normalize_eq_self).symm)
end GlobalTheory.GLq.Label
