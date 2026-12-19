-- Prove2me | solution 1 for GlobalTheory.NL.DefectTorsion.defect_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:59:05.504516+00:00
-- url     : https://prove2.me/submissions/667fbc34-0d14-43a9-a8e6-80939ba235a4

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fKsOntoUpToPow
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumpsStatement
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefectTorsionSecondCohomologyKernel
import Theorems.hex_08.hex_ef.Thm_P2M_GlobalTheory_NL_DefectTorsion___mem_30e7514c01f7
import Theorems.hex_7b.hex_c5.Thm_GlobalTheory_NL_DefectTorsion_lift_multiple
import Theorems.hex_f4.hex_76.Thm_GlobalTheory_NL_DefectTorsion_defect_of_lift
import Theorems.hex_8c.hex_73.Thm_GlobalTheory_NL_DefectTorsion_jumpsLet_quot
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_85.hex_45.Thm_GlobalTheory_EtaleExact_DD_exact
import Theorems.hex_a3.hex_72.Thm_GlobalTheory_HerrFull_fontaine_decompletion
import Theorems.hex_47.hex_04.Thm_GlobalTheory_HerrFull_herr_a_and_natural
import Theorems.hex_52.hex_70.Thm_GlobalTheory_NL_JumpsSES_jumps_ses_and_one
import Theorems.hex_db.hex_49.Thm_GlobalTheory_NL_RightExactKs_h1fKs_onto_up_to_pow
import Theorems.hex_ad.hex_bf.Thm_GlobalTheory_NL_WachLatticeTrivialModUniformizer_wachLattice_galois_trivial_mod_uniformizer
import Theorems.hex_d9.hex_08.Thm_GlobalTheory_T_H1f_class_wach_pair_filtration_jumps
import Theorems.hex_0d.hex_d1.Thm_GlobalTheory_T_mem_wachN_of_map_mem_saturated
import Theorems.hex_17.hex_7c.Thm_GlobalTheory_T_wachIntegralComplex_cocycle_class_finite
import Theorems.hex_6e.hex_04.Thm_GlobalTheory_T_wachLattice_heights_from_hodgeJumps
import Theorems.hex_d4.hex_59.Thm_GlobalTheory_T_wachN_cokernel_killed_by_power
import Theorems.hex_1c.hex_3e.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_c096b9fc0d83


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.DefectTorsion
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.NL.DefectTorsion
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), Pr2d D HW F := by
  intro D HW F Cm l _ K s LL h T₀ T₁ T₂ ι π M hh c₀ c₁ c₂ hJ hses
  have : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  obtain ⟨hinj, hex, -⟩ := GlobalTheory.EtaleExact.DD_exact D HW F (GlobalTheory.HerrFull.fontaine_decompletion D HW F)
    l K s LL h T₀ T₁ T₂ ι π hses
  have hsat := GlobalTheory.T.mem_wachN_of_map_mem_saturated D HW F l K s LL h T₀ T₁ T₂ ι π c₀ c₁ c₂ hses
  have h2 := GlobalTheory.NL.WachLatticeTrivialModUniformizer.wachLattice_galois_trivial_mod_uniformizer D HW F Cm l K s LL h T₁ c₁
  have hP5 := GlobalTheory.T.wachLattice_heights_from_hodgeJumps D HW F Cm l K s LL h T₁ M hh c₁ hJ
  have hφ : ∀ x ∈ ((HW l).W K s LL h).N T₁,
      ((HW l).W K s LL h).Q ^ mx M • ((HW l).W K s LL h).φD T₁ x ∈ ((HW l).W K s LL h).N T₁ :=
    fun x hx => φ_mem ((HW l).W K s LL h) T₁ M hh hP5 x hx
  have hc₁ := GlobalTheory.T.wachIntegralComplex_cocycle_class_finite D HW F l K s LL h T₁ M hh c₁ hJ
  have hj := (GlobalTheory.NL.JumpsSES.jumps_ses_and_one D HW l K s LL h T₀ T₁ T₂ ι π c₁ hses).1
  have hJ₂ := jumpsLet_quot ((HW l).W K s LL h) M hh hj hJ
  have hc₂ := GlobalTheory.T.wachIntegralComplex_cocycle_class_finite D HW F l K s LL h T₂ M hh c₂ hJ₂
  obtain ⟨cc, hcz⟩ := GlobalTheory.T.wachN_cokernel_killed_by_power D HW F Cm l K s LL h T₀ T₁ T₂ ι π c₀ c₁ c₂ hses
  have hrex := GlobalTheory.NL.RightExactKs.h1fKs_onto_up_to_pow D HW l K s LL h T₁ T₂ π hses.2.1 c₁ c₂
  have hc3 := GlobalTheory.T.H1f_class_wach_pair_filtration_jumps D HW F Cm l K s LL h T₁ c₁ M hh hJ
  have hnat : ((HW l).W K s LL h).ClNat := (GlobalTheory.HerrFull.herr_a_and_natural D HW F l K s LL h).2.2
  refine defect_of_lift ((HW l).W K s LL h) ι π (mx M) hinj hex hsat h2 hφ hc₁.1 ?_ hses
  intro y₂ z₂ hy₂ hz₂ hyz₂
  rw [hp]
  exact lift_multiple ((HW l).W K s LL h) π l (mx M) c₁ c₂ hnat h2 hφ hc₂ ⟨cc, fun z hz => (hcz z hz).1⟩
    hrex hc3 y₂ z₂ hy₂ hz₂ hyz₂
end GlobalTheory.NL.DefectTorsion
