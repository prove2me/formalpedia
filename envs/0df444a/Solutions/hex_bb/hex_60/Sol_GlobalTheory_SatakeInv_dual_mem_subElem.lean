-- Prove2me | solution 1 for GlobalTheory.SatakeInv.dual_mem_subElem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:03:32.263516+00:00
-- url     : https://prove2.me/submissions/f65bc193-d2c0-44f8-8334-4013ad575c72

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_e6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegralStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
import Definitions.hex_16.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInv
import Theorems.hex_6e.hex_a7.Thm_GlobalTheory_SatakeInv_glMap_scalGL_std
import Theorems.hex_2f.hex_5d.Thm_GlobalTheory_SatakeInv_glMap_tinv_inv_le_iff
import Theorems.hex_63.hex_7d.Thm_GlobalTheory_SatakeInv_relIndex_tinv_inv
import Theorems.hex_49.hex_e1.Thm_GlobalTheory_LatHecke_glMap_le_glMap_iff
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_LatHecke_relIndex_glMap
import Theorems.hex_2d.hex_e1.Thm_P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open GlobalTheory.LatHecke GlobalTheory.RowSatakeBound Matrix
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r : ℕ}
variable [Finite (IsLocalRing.ResidueField O)]
namespace GlobalTheory.SatakeInv
theorem _root_.solution {k : ℕ} (hk : k ≤ r) (ϖ : O) (u : Kˣ) (hϖ : Irreducible ϖ)
    (hu : (u : K) = algebraMap O K ϖ) (g : GL (Fin r) K)
    (hg : g • std O K r ∈ subElem k (std O K r)) :
    (scalGL u * tinv g) • std O K r ∈ subElem (r - k) (std O K r) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  change glMap g (std O K r).1 ≤ (std O K r).1 at h1
  change (glMap g (std O K r).1).toAddSubgroup.relIndex (std O K r).1.toAddSubgroup = qRes O ^ k at h2
  change IsLocalRing.maximalIdeal O • (std O K r).1 ≤ glMap g (std O K r).1 at h3
  have hz := glMap_scalGL_std O K r ϖ u hϖ hu
  have h3' : glMap (scalGL u) (std O K r).1 ≤ glMap g (std O K r).1 := hz ▸ h3
  have eΦ : scalGL u * tinv g = (tinv (g⁻¹ * scalGL u))⁻¹ := by
    rw [map_mul, map_inv, tinv_scalGL', _root_.mul_inv_rev, inv_inv, inv_inv]
  have ha : glMap (scalGL u * tinv g) (std O K r).1 ≤ (std O K r).1 := by
    rw [eΦ, glMap_tinv_inv_le_iff]
    have := (glMap_le_glMap_iff g⁻¹ _ _).2 h3'
    rwa [← glMap_mul, ← glMap_mul, inv_mul_cancel, glMap_one] at this
  have e : glMap (scalGL u) (std O K r).1 =
      glMap (scalGL u * tinv g) (glMap (tinv g)⁻¹ (std O K r).1) := by
    rw [← glMap_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hb : glMap (scalGL u) (std O K r).1 ≤ glMap (scalGL u * tinv g) (std O K r).1 := by
    rw [e, glMap_le_glMap_iff, glMap_tinv_inv_le_iff]; exact h1
  have hidx1 : (glMap (scalGL u) (std O K r).1).toAddSubgroup.relIndex
      (glMap (scalGL u * tinv g) (std O K r).1).toAddSubgroup = qRes O ^ k := by
    rw [e, relIndex_glMap, relIndex_tinv_inv g h1 h3, h2]
  have hmul := AddSubgroup.relIndex_mul_relIndex (glMap (scalGL u) (std O K r).1).toAddSubgroup
    (glMap (scalGL u * tinv g) (std O K r).1).toAddSubgroup (std O K r).1.toAddSubgroup hb ha
  have hmax := relIndex_maxMul (std O K r)
  rw [maxMul_val, ← hz] at hmax
  rw [hidx1, hmax] at hmul
  refine ⟨⟨ha, ?_⟩, hz ▸ hb⟩
  have hq : 0 < qRes O ^ k := pow_pos (lt_of_lt_of_le two_pos two_le_qRes) _
  refine Nat.eq_of_mul_eq_mul_left hq ?_
  exact hmul.trans (by rw [← pow_add, Nat.add_sub_cancel' hk])
end GlobalTheory.SatakeInv
