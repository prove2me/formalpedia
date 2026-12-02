-- Prove2me | solution 1 for GlobalTheory.SatakeInv.relIndex_tinv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:58:49.986449+00:00
-- url     : https://prove2.me/submissions/4c7acf3a-d930-4187-ad97-e7ed2039d9f2

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_f7.hex_0a.Thm_GlobalTheory_SatakeInv_relIndex_eq_pow_rank
import Theorems.hex_78.hex_47.Thm_GlobalTheory_SatakeInv_glMap_std_le_iff
import Theorems.hex_6e.hex_a7.Thm_GlobalTheory_SatakeInv_glMap_scalGL_std
import Theorems.hex_2f.hex_5d.Thm_GlobalTheory_SatakeInv_glMap_tinv_inv_le_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_49.hex_e1.Thm_GlobalTheory_LatHecke_glMap_le_glMap_iff
import Theorems.hex_a5.hex_dc.Thm_GlobalTheory_SatakeInv_scalGL_comm
import Theorems.hex_f1.hex_dc.Thm_GlobalTheory_SatakeInv_tinv_inv_val
import Theorems.hex_2d.hex_e1.Thm_P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3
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
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.SatakeInv
theorem _root_.solution {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
    (g : GL (Fin r) K) (h1 : glMap g (std O K r).1 ≤ (std O K r).1)
    (h3 : IsLocalRing.maximalIdeal O • (std O K r).1 ≤ glMap g (std O K r).1) :
    (glMap (tinv g)⁻¹ (std O K r).1).toAddSubgroup.relIndex (std O K r).1.toAddSubgroup =
      (glMap g (std O K r).1).toAddSubgroup.relIndex (std O K r).1.toAddSubgroup := by
  have hint := (glMap_std_le_iff O K r g).1 h1
  choose A hA using hint
  let A' : Matrix (Fin r) (Fin r) O := Matrix.of A
  have hg : (g : Matrix (Fin r) (Fin r) K) = A'.map (algebraMap O K) := by
    ext i j; exact (hA i j).symm
  have hgt : (((tinv g)⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = A'ᵀ.map (algebraMap O K) := by
    rw [tinv_inv_val, hg, Matrix.transpose_map]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h0 : algebraMap O K ϖ ≠ 0 := by simpa using hϖ.ne_zero
  let u : Kˣ := Units.mk0 _ h0
  have hz := glMap_scalGL_std O K r ϖ u hϖ rfl
  have h3' : IsLocalRing.maximalIdeal O • (std O K r).1 ≤ glMap (tinv g)⁻¹ (std O K r).1 := by
    rw [← hz] at h3 ⊢
    have e1 : glMap (scalGL u) (std O K r).1 =
        glMap (tinv g)⁻¹ (glMap (tinv g * scalGL u) (std O K r).1) := by
      rw [← glMap_mul, inv_mul_cancel_left]
    have eΦ : tinv g * scalGL u = (tinv (g⁻¹ * scalGL u))⁻¹ := by
      rw [map_mul, map_inv, tinv_scalGL', _root_.mul_inv_rev, inv_inv, inv_inv, scalGL_comm]
    rw [e1, glMap_le_glMap_iff, eΦ, glMap_tinv_inv_le_iff]
    have := (glMap_le_glMap_iff g⁻¹ _ _).2 h3
    rwa [← glMap_mul, ← glMap_mul, inv_mul_cancel, glMap_one] at this
  rw [relIndex_eq_pow_rank O K r A' g hg h3, relIndex_eq_pow_rank O K r A'ᵀ _ hgt h3', Matrix.transpose_map, Matrix.rank_transpose]
end GlobalTheory.SatakeInv
