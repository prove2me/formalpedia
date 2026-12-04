-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.relIndex_preLat_inv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:12.797092+00:00
-- url     : https://prove2.me/submissions/72878741-3dfb-4584-a76f-38131e719cc5

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
import Theorems.hex_0c.hex_e2.Thm_GlobalTheory_LowerHeckeCount_smul_mem_preLat_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a2.hex_51.Thm_GlobalTheory_LowerHecke_mem_mLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]
namespace GlobalTheory.LowerHeckeCount
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) {s : Finset D}
    {g : GL D k} (hg : ∃ κ ∈ KO k D, ∃ κ' ∈ KO k D, g = κ * torusElt k D ϖ (indic s) * κ') :
    (preLat (g⁻¹).1).relIndex (mLat k D) ≠ 0 := by
  have hdiv : ∀ x : k, valuation k x < 1 → (ϖ : k)⁻¹ * x ∈ 𝒪[k] := by
    intro x hx
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀]
    have hle : valuation k x ≤ valuation k (ϖ : k) := by rw [hϖ]; exact le_uniformizer_iff.2 hx
    have hpos : valuation k (ϖ : k) ≠ 0 := by simp
    calc (valuation k (ϖ : k))⁻¹ * valuation k x ≤ (valuation k (ϖ : k))⁻¹ * valuation k (ϖ : k) :=
          by gcongr
      _ = 1 := inv_mul_cancel₀ hpos
  have hkey : ∀ x : 𝒪[k], x ∈ IsLocalRing.maximalIdeal 𝒪[k] ↔ valuation k (x : k) < 1 := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one]
    exact ⟨fun h => lt_of_le_of_ne x.2 h, fun h => h.ne⟩
  let r : mLat k D →+ (D → 𝓀[k]) :=
    { toFun := fun v i => IsLocalRing.residue 𝒪[k] ⟨(ϖ : k)⁻¹ * v.1 i, hdiv _ (mem_mLat.1 v.2 i)⟩
      map_zero' := by
        funext i
        have h0 : (⟨(ϖ : k)⁻¹ * ((0 : mLat k D) : D → k) i, hdiv _ (mem_mLat.1 (0 : mLat k D).2 i)⟩ : 𝒪[k]) = 0 :=
          Subtype.ext (by simp)
        simp only [h0, map_zero, Pi.zero_apply]
      map_add' := by
        intro v w
        funext i
        simp only [Pi.add_apply]
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [mul_add]) }
  have hle : r.ker ≤ (preLat (g⁻¹).1).addSubgroupOf (mLat k D) := by
    intro v hv
    rw [AddMonoidHom.mem_ker] at hv
    rw [AddSubgroup.mem_addSubgroupOf]
    have hu : (fun i => (ϖ : k)⁻¹ * v.1 i) ∈ mLat k D := by
      rw [mem_mLat]
      intro i
      have h0 := congrFun hv i
      have h1 := (IsLocalRing.residue_eq_zero_iff _).1 h0
      exact (hkey _).1 h1
    have e : (ϖ : k) • (fun i => (ϖ : k)⁻¹ * v.1 i) = v.1 := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (Units.ne_zero ϖ)]
    rw [← e]
    exact smul_mem_preLat_inv hϖ hg _ hu
  have : ((preLat (g⁻¹).1).addSubgroupOf (mLat k D)).FiniteIndex := AddSubgroup.finiteIndex_of_le hle
  exact this.index_ne_zero
end GlobalTheory.LowerHeckeCount
