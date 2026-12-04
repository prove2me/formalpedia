-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:45.403764+00:00
-- url     : https://prove2.me/submissions/5da052ce-1531-4795-aaa9-f19dc49f02d7

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_d9.hex_5b.Thm_GlobalTheory_MomT_CosetSum_sm
import Theorems.hex_3a.hex_9a.Thm_GlobalTheory_MomT_CosetSum_relIndex_smulLat
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_MomT_mem_smulLat
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {X : Fields} {a b : ℕ}
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution (M M'' B Z : Submodule (𝓞 X.E) (HomE X.E a b)) (π : 𝓞 X.E) (f : X.E) (g p : ℕ) (hp : p.Prime) (hg : g.Coprime p)
    (h1 : ∀ y ∈ M, (π : X.E) • y ∈ M'') (hb : ∀ y ∈ M, ((g : X.E) * (π : X.E)) • y ∈ B)
    (hZ : ∀ y ∈ M, f • y ∈ Z ↔ y ∈ smulLat (π : X.E) M)
    (hfin : (smulLat ((g : X.E) * (π : X.E)) M).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0) (J : Finset (HomE X.E a b))
    (hJ : IsReps Z.toAddSubgroup (smulLat f (M ⊓ M'')).toAddSubgroup J) :
    ∃ u : ℕ, ¬ p ∣ u ∧ B.toAddSubgroup.relIndex M.toAddSubgroup ∣ u * (J.card * M''.toAddSubgroup.relIndex M.toAddSubgroup) := by
  obtain ⟨-, r2, -, -, r5⟩ := GlobalTheory.T.addSubgroup_reps_existence_card_sum (HomE X.E a b)
  have l1 : (smulLat ((g : X.E) * (π : X.E)) M).toAddSubgroup ≤ (smulLat (π : X.E) M).toAddSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_smulLat _ _ _).2 ⟨(g : X.E) • y, sm M g hy rfl, by
      change _ = ((g : X.E) * (π : X.E)) • y
      module⟩
  have l2 : (smulLat (π : X.E) M).toAddSubgroup ≤ (M ⊓ M'').toAddSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨sm M π hy rfl, h1 y hy⟩
  have l3 : (M ⊓ M'').toAddSubgroup ≤ M.toAddSubgroup := fun y hy => hy.1
  have l4 : (smulLat ((g : X.E) * (π : X.E)) M).toAddSubgroup ≤ B.toAddSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb y hy
  refine ⟨(smulLat ((g : X.E) * (π : X.E)) M).toAddSubgroup.relIndex (smulLat (π : X.E) M).toAddSubgroup, r5 _ _ g p hp hg ?_ ?_, ?_⟩
  · exact fun h0 => hfin (AddSubgroup.relIndex_eq_zero_of_le_right (l2.trans l3) h0)
  · rintro _ ⟨y, hy, rfl⟩
    refine (mem_smulLat _ _ _).2 ⟨y, hy, ?_⟩
    change _ = g • ((π : X.E) • y)
    rw [← Nat.cast_smul_eq_nsmul X.E, smul_smul]
  · have e : M''.toAddSubgroup.relIndex M.toAddSubgroup = (M ⊓ M'').toAddSubgroup.relIndex M.toAddSubgroup :=
      (AddSubgroup.inf_relIndex_left M.toAddSubgroup M''.toAddSubgroup).symm
    rw [r2 _ _ _ hJ, relIndex_smulLat f _ (M ⊓ M'') (smulLat (π : X.E) M).toAddSubgroup fun y hy => hZ y hy.1, e,
      AddSubgroup.relIndex_mul_relIndex _ _ _ l2 l3, AddSubgroup.relIndex_mul_relIndex _ _ _ l1 (l2.trans l3)]
    exact AddSubgroup.relIndex_dvd_of_le_left _ l4
end GlobalTheory.MomT.CosetSum
