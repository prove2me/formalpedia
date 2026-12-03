-- Prove2me | solution 1 for GlobalTheory.EtC.PicardFirstCohomology.UCoc_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:43:30.045772+00:00
-- url     : https://prove2.me/submissions/90d76924-15c5-4227-9ec4-944974d174d0

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
import Definitions.hex_17.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCocycleCoboundaryIffStatement
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnitsStatement
import Definitions.hex_ae.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocyclesStatement
import Definitions.hex_f2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatPicMapAlgebraEqOneStatement
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroup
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PicardFirstCohomology
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.EtC.PicardFirstCohomology
theorem _root_.solution {B' : Type} [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') {w : (B ⊗[A] B)ˣ} (hw : UCoc A B w)
    {w' : (B' ⊗[A] B')ˣ} (hw' : (w' : B' ⊗[A] B') = Algebra.TensorProduct.map φ φ (w : B ⊗[A] B)) : UCoc A B' w' := by
  have e1 : ∀ t : B ⊗[A] B, Algebra.TensorProduct.map (AlgHom.id A B')
      (Algebra.TensorProduct.includeRight : B' →ₐ[A] B' ⊗[A] B') (Algebra.TensorProduct.map φ φ t) =
      Algebra.TensorProduct.map φ (Algebra.TensorProduct.map φ φ) (Algebra.TensorProduct.map (AlgHom.id A B)
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have e2 : ∀ t : B ⊗[A] B, Algebra.TensorProduct.map (AlgHom.id A B')
      (Algebra.TensorProduct.includeLeft : B' →ₐ[A] B' ⊗[A] B') (Algebra.TensorProduct.map φ φ t) =
      Algebra.TensorProduct.map φ (Algebra.TensorProduct.map φ φ) (Algebra.TensorProduct.map (AlgHom.id A B)
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have e3 : ∀ t : B ⊗[A] B, (Algebra.TensorProduct.includeRight : B' ⊗[A] B' →ₐ[A] B' ⊗[A] (B' ⊗[A] B'))
      (Algebra.TensorProduct.map φ φ t) = Algebra.TensorProduct.map φ (Algebra.TensorProduct.map φ φ)
      ((Algebra.TensorProduct.includeRight : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)) t) := by
    intro t
    simp
  unfold UCoc at hw ⊢
  rw [hw', e1, e2, e3, ← map_mul, hw]
end GlobalTheory.EtC.PicardFirstCohomology
