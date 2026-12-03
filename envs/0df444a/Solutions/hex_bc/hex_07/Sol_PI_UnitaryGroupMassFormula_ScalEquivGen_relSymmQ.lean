-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.relSymmQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:10:01.707235+00:00
-- url     : https://prove2.me/submissions/96593db3-cae5-4c19-af4f-3b6236f9bb08

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_90.hex_4a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapXQ
import Theorems.hex_ad.hex_1f.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XflagSymmQ
import Theorems.hex_8b.hex_c0.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_pairSymmQ
import Theorems.hex_6d.hex_f3.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_ndOfQ
import Theorems.hex_95.hex_a9.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memThPairsQ
import Theorems.hex_e3.hex_df.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_scalar_factor_eq_one_of_le
import Theorems.hex_76.hex_04.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thEq__Q_9099e00d716d
import Theorems.hex_cb.hex_a4.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_scalarSymmQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r k g : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hdim : finrank E S.V = k + 2 * r + 1)
    (hF : IsLift Λ F) (hL' : IsLift Λ F') (hG' : Gval F F' ≠ 0) (hL'' : IsLift Λ F'')
    (hG'' : Gval F F'' ≠ 0) (h : PI.ScalPairs.ScalRel Λ g k F F' F'') :
    PI.ScalPairs.ScalRel Λ g k F F'' F' := by
  obtain ⟨β, hP, hs, hS⟩ := h
  have n' := ndOfQ hΛ hF hL' hG'
  have n'' := ndOfQ hΛ hF hL'' hG''
  refine ⟨β.symm, pairSymmQ hP, scalar_factor_eq_one_of_le hdim n'' ?_, scalarSymmQ hP.2.1 hS⟩
  intro x hx
  rw [← thEq''Q hΛ hdim n' n'' hs] at hx
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  rw [memThPairsQ] at hp
  refine Submodule.mem_map.mpr ⟨(p.2, p.1), memThPairsQ.mpr ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, ?_⟩, ?_⟩, rfl⟩
  · show p.2 - p.1 ∈ Xsp F
    rw [← neg_sub]
    exact neg_mem hp.1.2
  · show β.symm p.2 - p.1 ∈ Xsp F'
    have e : β.symm p.2 - p.1 = -(β.symm (β p.1 - p.2)) := by
      rw [map_sub, LinearEquiv.symm_apply_apply]
      abel
    rw [e]
    exact neg_mem (mapXQ (XflagSymmQ hP.2.1) hp.2)
end PI.UnitaryGroupMassFormula.ScalEquivGen
