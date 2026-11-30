-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:39.025761+00:00
-- url     : https://prove2.me/submissions/9e3149b8-62cf-461a-a1da-ab307959fbbe

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
theorem _root_.solution {S : Type} [CommRing S] [IsNoetherianRing S] {X E Y : Type*} [AddCommGroup X] [Module S X]
    [AddCommGroup E] [Module S E] [AddCommGroup Y] [Module S Y] [Module.Finite S Y]
    (π : E →ₗ[S] X) (hπ : Function.Surjective π) (ε : E →ₗ[S] Y) (A : Submodule S X) (hA : A.FG)
    (hk : ∀ e, ε e = 0 → π e ∈ A) : Module.Finite S X := by
  have hle : LinearMap.ker ε ≤ LinearMap.ker (A.mkQ ∘ₗ π) := fun e he => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hk e he
  have hs : Function.Surjective
      ((LinearMap.ker ε).liftQ (A.mkQ ∘ₗ π) hle ∘ₗ ε.quotKerEquivRange.symm.toLinearMap) := by
    intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective A x
    obtain ⟨e, rfl⟩ := hπ x
    refine ⟨ε.quotKerEquivRange (Submodule.Quotient.mk e), ?_⟩
    simp
  have : IsNoetherian S Y := isNoetherian_of_isNoetherianRing_of_finite S Y
  have : Module.Finite S (X ⧸ A) := Module.Finite.of_surjective _ hs
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker A.mkQ ?_ ?_⟩
  · rw [Submodule.map_top, Submodule.range_mkQ]
    exact Module.Finite.fg_top
  · rwa [top_inf_eq, Submodule.ker_mkQ]
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
