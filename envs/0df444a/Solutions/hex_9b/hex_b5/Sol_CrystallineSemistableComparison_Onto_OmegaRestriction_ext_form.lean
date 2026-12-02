-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.OmegaRestriction.ext_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:07:12.328274+00:00
-- url     : https://prove2.me/submissions/335c81c5-275f-404d-b6c3-4c94a728123d

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Theorems.hex_28.hex_fc.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_ext_v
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
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.Onto.OmegaRestriction
theorem _root_.solution {V V' : Z.Opens} (h : V' ≤ V) (k : inU q V' ≤ inU q V) (Λ' : Lifts q V') {a : ℕ}
    (g₀ : Sec q V) (g : Fin a → Sec q V) (s : ComposableArrows (inU q V').FullSubcategory a) :
    (ext q h Λ').form g₀ g (s ⋙ ObjectProperty.ιOfLE k) = Λ'.form (rs h g₀) (fun j => rs h (g j)) s := by
  have hv : ∀ (j : Fin (a + 1)) (x : Sec q V),
      (ext q h Λ').v ((s ⋙ ObjectProperty.ιOfLE k).obj j) x = Λ'.v (s.obj j) (rs h x) :=
    fun j x => ext_v q h k Λ' (s.obj j) x
  simp only [Lifts.form, hv]
  rfl
end CrystallineSemistableComparison.Onto.OmegaRestriction
