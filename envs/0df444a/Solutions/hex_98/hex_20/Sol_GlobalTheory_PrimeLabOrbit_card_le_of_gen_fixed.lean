-- Prove2me | solution 1 for GlobalTheory.PrimeLabOrbit.card_le_of_gen_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:59.095501+00:00
-- url     : https://prove2.me/submissions/63b4b415-f30f-4ae8-9e15-2ccff559e64b

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbits
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_PrimeLabOrbit_aeval_pow_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.PrimeLabOrbit
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.PrimeLabOrbit
theorem _root_.solution {L : Type} [Field L] [Algebra (ZMod g) L] [Fintype L] {k : ℕ} (hk : 0 < k) {x : L}
    (hgen : ∀ y : L, ∃ Q : (ZMod g)[X], aeval x Q = y) (hx : x ^ g ^ k = x) : Fintype.card L ≤ g ^ k := by
  have hq : 1 < g ^ k := Nat.one_lt_pow hk.ne' hg.out.one_lt
  set f : L[X] := X ^ (g ^ k) - X with hf
  have hf0 : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hfix : ∀ y : L, y ^ g ^ k = y := by
    intro y
    obtain ⟨Q, rfl⟩ := hgen y
    rw [← aeval_pow_frob, hx]
  have hsub : (Finset.univ : Finset L) ⊆ f.roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot, hf, eval_sub, eval_pow, eval_X, hfix y, sub_self]
  calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
    _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f
    _ = g ^ k := FiniteField.X_pow_card_sub_X_natDegree_eq L hq
end GlobalTheory.PrimeLabOrbit
