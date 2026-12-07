-- Prove2me | solution 1 for PositivityTheory.LocInh.graded_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:20.812602+00:00
-- url     : https://prove2.me/submissions/3285a979-450e-4569-ba6c-a2b53c5ac2c0

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_f2.hex_1b.Thm_PositivityTheory_LocInh_tiedA_graded_ne
import Theorems.hex_25.hex_23.Thm_PositivityTheory_LocInh_tiedA_graded_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def
import Theorems.hex_bb.hex_dc.Thm_PositivityTheory_LocInh_GaloisCommutant_oD_apply
import Theorems.hex_15.hex_99.Thm_PositivityTheory_LocInh_inv_galBdRField_eq
import Theorems.hex_d0.hex_7c.Thm_PositivityTheory_LocInh_inv_restrictScalars_mem
import Theorems.hex_da.hex_cc.Thm_PositivityTheory_LocInh_tie_fil_zero
import Theorems.hex_f4.hex_30.Thm_PositivityTheory_LocInh_tie_o


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
namespace PositivityTheory.LocInh
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
    (TT : LocTied6 l P AI) (Θ : MainNotions.LocalSituation.ThetaL P AI) (K : FinExt l) (n : ℤ)
    (e : P.R.BdR) (he : e ∈ (P.PD K).Fil n)
    (hg : ∀ g, (P.PD K).actdR g e - e ∈ (P.PD K).Fil (n + 1)) :
    ∃ κ ∈ (P.PD K).Fil 0, (∀ g, (P.PD K).actdR g κ = κ) ∧ (n ≠ 0 → κ = 0) ∧
      e - κ ∈ (P.PD K).Fil (n + 1) := by
  have := K.2
  have he' := (TT.fil K n e).1 he
  have hg' : ∀ σ : Gal(PadicAlgCl l/K.1), σ • TT.eD e - TT.eD e ∈ Per6.FilD l (n + 1) := fun σ => by
    have h := (TT.fil K _ _).1 (hg ⟨_, inv_restrictScalars_mem K σ⟩)
    rw [map_sub, P.PD_actdR, TT.actD] at h
    rw [GroundTheory.PAdicHodge.gal_smul_bDeRham_def, inv_galBdRField_eq]
    exact h
  by_cases hn : n = 0
  · subst hn
    obtain ⟨k, hk⟩ := tiedA_graded_zero K.1 he' hg'
    have e1 : TT.eD (algebraMap (Om l) P.R.BdR k) = algebraMap (Per6.BdRp l) (Per6.BdR l)
        (GroundTheory.PAdicHodge.algClToBdR l k) := (tie_o TT _).trans (GaloisCommutant.oD_apply _)
    refine ⟨algebraMap (Om l) P.R.BdR k, (tie_fil_zero TT K _).2 ⟨_, e1⟩, fun g => ?_,
      fun h => absurd rfl h, (TT.fil K _ _).2 ?_⟩
    · rw [P.PD_actdR, P.actQdR_Om, (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ k.2]
    · rw [map_sub, e1]
      exact hk
  · refine ⟨0, zero_mem _, fun g => map_zero _, fun _ => rfl, ?_⟩
    rw [sub_zero]
    exact (TT.fil K _ _).2 (tiedA_graded_ne K.1 hn he' hg')
end PositivityTheory.LocInh
