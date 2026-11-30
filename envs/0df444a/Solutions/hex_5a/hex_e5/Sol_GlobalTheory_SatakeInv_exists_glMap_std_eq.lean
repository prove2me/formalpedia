-- Prove2me | solution 1 for GlobalTheory.SatakeInv.exists_glMap_std_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:01.912972+00:00
-- url     : https://prove2.me/submissions/369b14ad-1155-43f4-9d62-46dec588841b

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_99.hex_1c.Thm_GlobalTheory_SatakeInv_mem_std_iff
import Theorems.hex_de.hex_7f.Thm_P2M_GlobalTheory_SatakeInv_exists_matrix_of_isLattice__dd6300e15c28
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix
namespace GlobalTheory.SatakeInv
theorem _root_.solution (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (L : Lat O K r) :
    ∃ h : GL (Fin r) K, glMap h (std O K r).1 = L.1 := by
  haveI := L.2
  obtain ⟨B, hB⟩ := exists_matrix_of_isLattice' (R := O) (K := K) L.1
  refine ⟨B, ?_⟩
  ext x
  rw [hB]
  have e : (∀ i, ((B⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).mulVec x i ∈ (algebraMap O K).range) ↔
      ((B⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).mulVec x ∈ (std O K r).1 := (mem_std_iff _).symm
  rw [e]
  simp only [glMap, Submodule.mem_map, LinearMap.coe_restrictScalars, Matrix.toLin'_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
end GlobalTheory.SatakeInv
