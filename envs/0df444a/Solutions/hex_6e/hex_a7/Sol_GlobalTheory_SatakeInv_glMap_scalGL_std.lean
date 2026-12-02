-- Prove2me | solution 1 for GlobalTheory.SatakeInv.glMap_scalGL_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:50.249167+00:00
-- url     : https://prove2.me/submissions/3d6d0429-65a9-40a7-94b0-09e8c4dd8862

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_dc.hex_ef.Thm_GlobalTheory_LatHecke_smul_def
import Theorems.hex_3f.hex_5a.Thm_GlobalTheory_SatakeInv_scalGL_val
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
theorem _root_.solution (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (ϖ : O) (u : Kˣ) :
    Irreducible ϖ → (u : K) = algebraMap O K ϖ →
    glMap (scalGL u) (std O K r).1 = IsLocalRing.maximalIdeal O • (std O K r).1 := by
  intro hϖ hu
  rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul]
  have hf : ∀ y : Fin r → K,
      Matrix.toLin' ((scalGL u : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) y = ϖ • y := by
    intro y
    rw [scalGL_val, Matrix.toLin'_apply, Matrix.scalar_apply]
    ext i
    rw [Matrix.mulVec_diagonal]
    simp [hu, Algebra.smul_def]
  ext x
  simp only [glMap, Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists,
    LinearMap.coe_restrictScalars, hf]
end GlobalTheory.SatakeInv
