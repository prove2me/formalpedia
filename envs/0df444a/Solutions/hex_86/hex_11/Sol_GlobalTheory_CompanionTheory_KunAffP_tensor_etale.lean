-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.tensor_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:19:41.452418+00:00
-- url     : https://prove2.me/submissions/a1605394-c19d-47af-b160-a7531dbc2afe

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_ea.hex_11.Thm_GlobalTheory_CompanionTheory_KunAffP_etale_map_left
import Theorems.hex_b9.hex_d0.Thm_GlobalTheory_CompanionTheory_KunAffP_etale_map_right
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [CommRing K]
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (ψ : TensorProduct K A B ≃ₐ[K] C) {d d' : ℕ} (x : Fin d → A) (y : Fin d' → B)
    (hx : (MvPolynomial.eval₂Hom (algebraMap K A) x : MvPolynomial (Fin d) K →+* A).Etale)
    (hy : (MvPolynomial.eval₂Hom (algebraMap K B) y : MvPolynomial (Fin d') K →+* B).Etale) :
    (MvPolynomial.eval₂Hom (algebraMap K C) (Fin.append (fun i => ψ (x i ⊗ₜ 1)) (fun i => ψ (1 ⊗ₜ y i))) :
      MvPolynomial (Fin (d + d')) K →+* C).Etale := by
  have s₁ := etale_map_left (T := MvPolynomial (Fin d') K) (MvPolynomial.aeval (R := K) x) hx
  have s₂ := etale_map_right (T := A) (MvPolynomial.aeval (R := K) y) hy
  have u : (polyEquiv (K := K) d d').toAlgHom.toRingHom.Etale := RingHom.Etale.of_bijective (polyEquiv (K := K) d d').bijective
  have v : ψ.toAlgHom.toRingHom.Etale := RingHom.Etale.of_bijective ψ.bijective
  have h := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ u s₁) s₂) v
  convert h using 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [polyEquiv]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [polyEquiv, Fin.append_left, Fin.append_right]
end GlobalTheory.CompanionTheory.KunAffP
