-- Prove2me | solution 1 for GlobalTheory.EtC.RowVanish.dcl_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:02:11.849592+00:00
-- url     : https://prove2.me/submissions/4141cb86-f528-4cde-ba57-20ca0d1aef9d

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Theorems.hex_a5.hex_a1.Thm_GlobalTheory_EtC_HCElements_chains_X_isZero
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
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.RowVanish
theorem _root_.solution (P : PSh) (m : ℤ) (t : (free R).obj P ⟶ (res R F).X m) (ht) (h0 : dcl P m t ht = 0) :
    ∃ u : (free R).obj P ⟶ (res R F).X (m - 1), t = u ≫ (res R F).d (m - 1) m := by
  rw [dcl, CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ (m - 1) (by omega)] at h0
  obtain ⟨β, hβ⟩ := h0
  have e := Cochain.congr_v hβ (-((0 : ℕ) : ℤ)) m (by simp)
  rw [δ_v (m - 1) m (by omega) β _ m _ (m - 1) (-((0 : ℕ) : ℤ) + 1) (by omega) rfl] at e
  have hz : ((chains R).obj (disc.obj P)).d (-((0 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ) + 1) = 0 :=
    (chains_X_isZero R _ _ (by simp)).eq_of_tgt _ _
  rw [hz, zero_comp, smul_zero, add_zero] at e
  change _ = (Cochain.single _ m).v _ _ _ at e
  rw [Cochain.single_v] at e
  refine ⟨(chainsXIso R (disc.obj P) 0).inv ≫ β.v (-((0 : ℕ) : ℤ)) (m - 1) (by omega), ?_⟩
  rw [Category.assoc, e, Iso.inv_hom_id_assoc]
end GlobalTheory.EtC.RowVanish
