-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.divisor_good_off_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:44:41.81115+00:00
-- url     : https://prove2.me/submissions/92f65aab-c6dd-47e6-b0ad-d5352b676fc1

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_ae.hex_1e.Thm_CrystallineSemistableComparison_Onto_coord_empty_open
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_6f.hex_12.Thm_CrystallineSemistableComparison_Pb_coord_res
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (B : Blow q i π D d) (V' : Y.Opens) (σ' : (V' : Scheme.{0}) ⟶ D.Y) (hσ : σ' ≫ D.f = V'.ι)
    (hV' : V' ≤ π ⁻¹ᵁ B.U) (ha : IsAffineOpen V') (n : ℕ) (c : Coord (π ≫ q) V' n) : DGood2 B V' σ' := by
  refine ⟨hσ, ha, fun V h hV => ?_⟩
  have hVU : V ≤ π ⁻¹ᵁ B.U := h.trans hV'
  have hbot : pullback.snd i π ⁻¹ᵁ V = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have h3 : π (pullback.snd i π x) ∈ (B.U : Set Z) := hVU hx
    rw [B.U_eq] at h3
    exact (h3 ⟨pullback.fst i π x, by simpa using congrArg (fun g : pullback i π ⟶ Z => g x) (pullback.condition (f := i) (g := π))⟩).elim
  have hu : IsUnit (B.f (Y.homOfLE h ≫ σ')) := B.unit _ (by
    intro x _
    have e : (Y.homOfLE h ≫ σ') ≫ D.f ≫ π = V.ι ≫ π := by
      rw [← Category.assoc, Category.assoc (Y.homOfLE h), hσ, Scheme.homOfLE_ι]
    rw [e]
    exact hVU x.2)
  have hu' : IsUnit (V.topIso.hom.hom (B.f (Y.homOfLE h ≫ σ'))) := hu.map _
  haveI : Subsingleton Γ(pullback i π, pullback.snd i π ⁻¹ᵁ V) := by rw [hbot]; infer_instance
  refine ⟨?_, ⟨0, by rw [hbot]; exact coord_empty_open _⟩, ?_, fun a ω hω => (hu'.smul_eq_zero).mp hω⟩
  · obtain ⟨c', -⟩ := coord_res c h hV
    exact ⟨n, ⟨c'⟩⟩
  · rw [Ideal.span_singleton_eq_top.mpr hu']
    exact eq_top_iff.mpr fun x _ => (RingHom.mem_ker).mpr (Subsingleton.elim _ _)
end CrystallineSemistableComparison.Onto
