-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupRep.cech_d_h0_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:22:33.18343+00:00
-- url     : https://prove2.me/submissions/16080d85-ebbd-45df-9317-2615c016c111

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CupRep
theorem _root_.solution (h : ∀ T : C, Φ.A.obj T) (u : ComposableArrows C 1) :
    vl (CH.d (CH.modF Φ.A) 0 (h0 h)) u = h (u.obj (Fin.last 1)) -
      (Φ.A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (h (u.obj 0)) := by
  have e0 : ∀ p : Fin 2, p = Fin.last 1 → (Φ.A.map (u.map (homOfLE (Fin.le_last p)))).hom (h (u.obj p)) =
      h (u.obj (Fin.last 1)) := by
    rintro p rfl
    have : (homOfLE (Fin.le_last (Fin.last 1)) : Fin.last 1 ⟶ Fin.last 1) = 𝟙 _ := Subsingleton.elim _ _
    rw [this, u.map_id, Φ.A.map_id]
    rfl
  have e1 : ∀ p : Fin 2, p = 0 → (Φ.A.map (u.map (homOfLE (Fin.le_last p)))).hom (h (u.obj p)) =
      (Φ.A.map (u.map (homOfLE (Fin.zero_le (Fin.last 1))))).hom (h (u.obj 0)) := by
    rintro p rfl
    rfl
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (show Φ.A.obj (u.obj (Fin.last 1)) from
    (Φ.A.map (u.map (homOfLE (Fin.le_last (i.succAbove (Fin.last 0)))))).hom (h (u.obj (i.succAbove (Fin.last 0))))) = _
  rw [Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • (Φ.A.map (u.map (homOfLE (Fin.le_last ((0 : Fin 2).succAbove (Fin.last 0)))))).hom
      (h (u.obj ((0 : Fin 2).succAbove (Fin.last 0)))) + (-1 : ℤ) ^ 1 •
      (Φ.A.map (u.map (homOfLE (Fin.le_last ((1 : Fin 2).succAbove (Fin.last 0)))))).hom
      (h (u.obj ((1 : Fin 2).succAbove (Fin.last 0)))) = _
  rw [e0 _ (by decide), e1 _ (by decide)]
  simp [sub_eq_add_neg]
end GlobalTheory.CompanionTheory.CupRep
