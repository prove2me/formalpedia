-- Prove2me | solution 1 for GlobalTheory.VertUnits.units_eq_const_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:39:40.050288+00:00
-- url     : https://prove2.me/submissions/e7d57c1f-30ee-4eab-9093-08fd3122ea7b

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_a8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsClosedPointsOfOriginStatement
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsGenericFibreOfClosedPointsStatement
import Definitions.hex_c1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsAllPrimesOfClosedFibreStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOriginStatement
import Definitions.hex_73.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationStrictHenselianEqConstMulUnit
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_VertUnits_main_of_divConstAll
import Theorems.hex_97.hex_8f.Thm_GlobalTheory_T_div_const_origin
import Theorems.hex_46.hex_a5.Thm_GlobalTheory_T_divisorsOfConstantsAllPrimes_of_closedFibre
import Theorems.hex_90.hex_83.Thm_GlobalTheory_T_divisorsOfConstantsClosedPoints_of_origin
import Theorems.hex_86.hex_f1.Thm_GlobalTheory_T_divisorsOfConstants_genericFibre_of_closedPoints
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_VertUnits_divConstLocal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnits
namespace GlobalTheory.VertUnits
theorem _root_.solution : ∀ (T O : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing O] [Algebra T O] [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O] [HenselianLocalRing O] [IsSepClosed (ResidueField O)], (∀ f : Polynomial T, f.Monic → 0 < f.natDegree → ∃ x : T, f.eval x = 0) → (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra (Polynomial T) O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Polynomial T) A) (_ : Algebra.Etale (Polynomial T) A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[(Polynomial T)] Si i)) → ∀ u : (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))ˣ, ∃ (c d : T) (w : Oˣ), c ≠ 0 ∧ d ≠ 0 ∧ (u : Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T))) * algebraMap O (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T))) (algebraMap T O d) = algebraMap O (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T))) (algebraMap T O c) * algebraMap O (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T))) (w : O) :=
  main_of_divConstAll (GlobalTheory.T.divisorsOfConstantsAllPrimes_of_closedFibre (divConstLocal_of
    (GlobalTheory.T.divisorsOfConstantsClosedPoints_of_origin GlobalTheory.T.div_const_origin) (GlobalTheory.T.divisorsOfConstants_genericFibre_of_closedPoints (GlobalTheory.T.divisorsOfConstantsClosedPoints_of_origin GlobalTheory.T.div_const_origin))))
end GlobalTheory.VertUnits
