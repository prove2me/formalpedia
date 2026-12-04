-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WittFlags.WittExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:13.31642+00:00
-- url     : https://prove2.me/submissions/ff960126-641f-4791-8529-a4122977e2af

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_5f.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittExistsHolds
import Theorems.hex_44.hex_71.Thm_Formalism_L2_SG_Pf_WittFlags_flag_witt
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_56.hex_9b.Thm_PI_InSClassConstW_e_eq
import Theorems.hex_bf.hex_af.Thm_PI_InSClassConstW_z_eq
import Theorems.hex_e5.hex_d2.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_e_eq
import Theorems.hex_98.hex_a7.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_eq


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WittFlags
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.WittFlags
theorem _root_.solution (D : D7) (X : HidaSetting D) : Formalism.L2.SG.TermTieOf.WittExists X := by
  have hT : ∀ u : D.what₂.Word, (((D.mem u).A.T : ℕ) : D.host.E) ≠ 0 := fun u =>
    Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero
  choose δ hδ he hz using fun u => flag_witt (hT u) rfl (X.Fu u) (Formalism.MainNotions.S.Inh.tie_flag0 D u)
  refine ⟨{ δ := δ, isom := hδ, e_eq := fun u a => ?_, z_eq := fun u => ?_ }⟩
  · have h := he u a
    rw [X.Fu_e u] at h
    exact h
  · have h := hz u
    rw [X.flagZVector u] at h
    exact h
end Formalism.L2.SG.Pf.WittFlags
