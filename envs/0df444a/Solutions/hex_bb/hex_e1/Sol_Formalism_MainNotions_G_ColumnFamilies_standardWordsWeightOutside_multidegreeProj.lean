-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardWordsWeightOutside_multidegreeProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:22:33.652453+00:00
-- url     : https://prove2.me/submissions/8d76bbbd-e065-4f57-97aa-1549ef0756f2

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_35.hex_52.Thm_Formalism_MainNotions_G_ColumnFamilies_multidegreeProj_eq_zero_of_ne
import Theorems.hex_35.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWord_mem_multihomogeneous
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_60.hex_42.Thm_Formalism_MainNotions_G_Joints_polProj_of_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (b : Fin N → ℕ) (x : MvPolynomial (Fin N × Fin m) F) (hx : x ∈ standardWordsWeightOutside F LL i pi) :
    polProj F b x ∈ Submodule.span F {H | ∃ P : PPath m N LL b, ∃ I : ℤ → Finset (Fin m),
      IsSt P.mu I ∧ P.mu i ∉ pi ∧ H = Psi F P.mu I} := by
  unfold standardWordsWeightOutside at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b', P, I, hI, hp, rfl⟩ := hy
    by_cases hb : b' = b
    · subst hb
      rw [polProj_of_mem _ _ (standardWord_mem_multihomogeneous F P I hI)]
      exact Submodule.subset_span ⟨P, I, hI, hp, rfl⟩
    · rw [multidegreeProj_eq_zero_of_ne b b' hb _ (standardWord_mem_multihomogeneous F P I hI)]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.MainNotions.G.ColumnFamilies
