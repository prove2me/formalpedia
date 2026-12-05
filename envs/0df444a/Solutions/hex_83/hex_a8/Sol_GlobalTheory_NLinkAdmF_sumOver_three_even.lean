-- Prove2me | solution 1 for GlobalTheory.NLinkAdmF.sumOver_three_even
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:06:15.637283+00:00
-- url     : https://prove2.me/submissions/d68e06de-a657-443e-9053-1ea4a4a19da8

import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesConditionTwoThree
import Theorems.hex_f5.hex_39.Thm_Formalism_MainNotions_N_FamilyRepresentationConstants_placesOver_finite
import Theorems.hex_60.hex_07.Thm_GlobalTheory_NLinkAdmF_placesOver_three_nonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLinkAdmF
theorem solution (D : D7) (c : ℝ) :
    TwistedPlaces.sumOver D 3 (fun _ => c / ((placesOver D.host.E 3).ncard : ℝ)) = c := by
  have hfin : (placesOver D.host.E 3).Finite := FamilyRepresentationConstants.placesOver_finite D.host.E 3 (by norm_num)
  have hpos : 0 < (placesOver D.host.E 3).ncard :=
    (Set.ncard_pos hfin).2 (placesOver_three_nonempty D)
  unfold TwistedPlaces.sumOver
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin]
  have : ((placesOver D.host.E 3).ncard : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
