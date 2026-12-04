-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.ring_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:08.338735+00:00
-- url     : https://prove2.me/submissions/a215be30-b2e8-45bb-a6c9-c3dfbac14757

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
open KaehlerDifferential
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] {d : ℕ}
    (J J' : Ideal B) (hJ : J * J ≤ J') (f f' : A →ₐ[K] B) (hf : ∀ g, f' g - f g ∈ J) (t : Fin d → A) (g : A) (p : Fin d → A)
    (hp : KaehlerDifferential.D K A g = ∑ i, p i • KaehlerDifferential.D K A (t i)) :
    f' g - f g - ∑ i, f (p i) * (f' (t i) - f (t i)) ∈ J' := by
  letI : Algebra A (B ⧸ J') := ((Ideal.Quotient.mk J').comp f.toRingHom).toAlgebra
  haveI : IsScalarTower K A (B ⧸ J') := .of_algebraMap_eq fun r => by
    change _ = Ideal.Quotient.mk J' (f (algebraMap K A r))
    rw [AlgHom.commutes]
    rfl
  have hsm : ∀ (x : A) (y : B), x • (Ideal.Quotient.mk J' y) = Ideal.Quotient.mk J' (f x * y) := fun x y => by
    rw [Algebra.smul_def, map_mul]
    rfl
  let dl : A →ₗ[K] B ⧸ J' := (Ideal.Quotient.mkₐ K J').toLinearMap ∘ₗ (f'.toLinearMap - f.toLinearMap)
  have hdl : ∀ x, dl x = Ideal.Quotient.mk J' (f' x - f x) := fun x => rfl
  let δ : Derivation K A (B ⧸ J') := Derivation.mk' dl fun x y => by
    rw [hdl, hdl, hdl, hsm, hsm, ← map_add]
    refine Ideal.Quotient.eq.2 (?_ : _ ∈ J')
    have := hJ (Ideal.mul_mem_mul (hf x) (hf y))
    convert this using 1
    simp only [map_mul]
    ring
  have hδ : ∀ x, δ x = Ideal.Quotient.mk J' (f' x - f x) := fun x => rfl
  have h := congrArg δ.liftKaehlerDifferential hp
  rw [map_sum] at h
  simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, hδ, hsm] at h
  rw [← map_sum] at h
  exact Ideal.Quotient.eq.1 h
end GlobalTheory.CompanionTheory.AffOmP
