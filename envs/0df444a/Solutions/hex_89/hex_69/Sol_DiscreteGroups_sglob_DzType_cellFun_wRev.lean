-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.cellFun_wRev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:52.70029+00:00
-- url     : https://prove2.me/submissions/f46863b9-46e3-412f-b1c9-ca574e239475

import Mathlib
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_2c.hex_75.Thm_DiscreteGroups_sglob_DzType_cellFun_eq
import Theorems.hex_d0.hex_35.Thm_DiscreteGroups_sglob_DzType_dl_one
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_c2.hex_06.Thm_DiscreteGroups_sglob_DzType_mem_KOne_of_unip
import Theorems.hex_f8.hex_1b.Thm_DiscreteGroups_sglob_DzType_val_le_of_mem_KO
import Theorems.hex_d5.hex_22.Thm_DiscreteGroups_sglob_DzType_valuation_unitri_lt
import Theorems.hex_91.hex_cb.Thm_DiscreteGroups_sglob_DzType_wRev_conj_apply
import Theorems.hex_7c.hex_51.Thm_DiscreteGroups_sglob_DzType_wRev_inv
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
variable (hS1 : KOne k (Fin m) ≤ S)
  (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
open Classical
include hS1 hS4
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (hS2 : S ≤ KO k (Fin m))
    (hS3 : ∀ y ∈ S, ∀ a b, a < b → valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a b) < 1)
    {c : GL (Fin m) k} (hc : c ∈ unipB k (Fin m)) :
    cellFun S (wRev k m * c⁻¹) = if c ∈ KOne k (Fin m) then 1 else 0 := by
  split_ifs with hK
  · have e : wRev k m * c⁻¹ = (((1 : parab k (eOne m)) : GL (Fin m) k)) * wRev k m * c⁻¹ := by simp
    rw [e, cellFun_eq hS4 1 (hS1 (inv_mem hK)), dl_one, Units.val_one]
  · rw [cellFun, dif_neg]
    rintro ⟨p, y, hy, e⟩
    apply hK
    have hy' : y = (wRev k m * (p : GL (Fin m) k)⁻¹ * wRev k m) * c⁻¹ :=
      calc y = ((p : GL (Fin m) k) * wRev k m)⁻¹ * ((p : GL (Fin m) k) * wRev k m * y) := by group
        _ = ((p : GL (Fin m) k) * wRev k m)⁻¹ * (wRev k m * c⁻¹) := by rw [← e]
        _ = (wRev k m)⁻¹ * (p : GL (Fin m) k)⁻¹ * wRev k m * c⁻¹ := by group
        _ = _ := by rw [wRev_inv]
    have hci : c⁻¹ ∈ unipB k (Fin m) := inv_mem hc
    have hX : ∀ i j, ((((wRev k m * (p : GL (Fin m) k)⁻¹ * wRev k m : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *
        ((c⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)) i j) = ((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) i j := by
      intro i j; rw [hy']; simp only [Units.val_mul]
    have hpi : ((p : GL (Fin m) k)⁻¹) ∈ parab k (eOne m) := inv_mem p.2
    have key := valuation_unitri_lt (valuation k)
      (((wRev k m * (p : GL (Fin m) k)⁻¹ * wRev k m : GL (Fin m) k) : Matrix (Fin m) (Fin m) k))
      (((c⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k))
      (fun i j hij => by
        rw [wRev_conj_apply]
        exact (mem_parab.1 hpi) (Fin.rev i) (Fin.rev j) (by simpa using Fin.rev_lt_rev.2 hij))
      (fun i => ((mem_unipB _).1 hci).2 i) (fun i j hij => ((mem_unipB _).1 hci).1 i j hij)
      (fun i j => by rw [hX]; exact val_le_of_mem_KO (hS2 hy) i j)
      (fun i => by rw [hX]; exact hS4 y hy i)
      (fun i j hij => by rw [hX]; exact hS3 y hy i j hij)
    have hK' : c⁻¹ ∈ KOne k (Fin m) := mem_KOne_of_unip hci key
    simpa using inv_mem hK'
end DiscreteGroups.sglob.DzType
