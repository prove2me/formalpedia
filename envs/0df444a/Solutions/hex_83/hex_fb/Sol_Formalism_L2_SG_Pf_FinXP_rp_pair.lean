-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.rp_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:20:42.153859+00:00
-- url     : https://prove2.me/submissions/9fefa146-6828-4c55-9959-d9f749370903

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_78.hex_45.Thm_Formalism_L2_SG_Pf_FinXP_iota_move
import Theorems.hex_32.hex_3d.Thm_Formalism_L2_SG_Pf_FinXP_beta_Xsp
import Theorems.hex_cf.hex_8e.Thm_Formalism_L2_SG_Pf_FinXP_beta_frame
import Theorems.hex_8c.hex_78.Thm_Formalism_L2_SG_Pf_FinXP_beta_aut
import Theorems.hex_04.hex_5e.Thm_Formalism_L2_SG_Pf_FinXP_xflag_map_of_frame
import Theorems.hex_eb.hex_c4.Thm_Formalism_L2_SG_Pf_FinXP_rp_moves
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
open Formalism.L2.SG.TermTieOf
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (hι : IotaRowC) (q : RP Y u u') :
    IsPair q.1.1.lam (lf D (X.Fu u)) (repF q.1.1) (repF q.1.2) (Bof q) (gS D) := by
  obtain ⟨n₁, n₂, m₁, m₂, hn₁, hn₂, hm₁, hm₂, hf₁, hz₁, hf₂, hz₂, hB, E1, hl, hl', hr⟩ := rp_moves q
  have hA := beta_aut q.l1 q.l2 hl hl'
  rw [E1, hB]
  have hBf : ∀ a, (n₂ * m₂ * (q.l2.lin * q.l1.lin⁻¹) * 1 * m₁⁻¹ * n₁⁻¹) (frame (repF q.1.1) a) = frame (repF q.1.2) a := by
    intro a
    rw [hf₁ a, hf₂ a, ← beta_frame q.l1 q.l2 a]
    show n₂ (m₂ ((q.l2.lin * q.l1.lin⁻¹) (m₁.symm (n₁.symm (n₁ (m₁ _)))))) = _
    rw [n₁.symm_apply_apply, m₁.symm_apply_apply]
  have hAut : IsAutLam (VS D) q.l1.lam (n₂ * m₂ * (q.l2.lin * q.l1.lin⁻¹) * 1 * m₁⁻¹ * n₁⁻¹) := by
    refine ⟨?_, ?_⟩
    · have hI := Formalism.HermitianLatticesTheory.isom (VS D).hT
      exact (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem
        ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem
          ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem hn₂.1.1 hm₂.1.1) hA.1) (Formalism.HermitianLatticesTheory.isom (VS D).hT).one_mem)
        ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hm₁.1.1)) ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem hn₁.1.1)
    · rw [gmap_mul, gmap_mul, gmap_mul, gmap_mul, gmap_mul, gmap_inv hn₁.1.2, gmap_inv hm₁.1.2, gmap_one, hA.2,
        hm₂.1.2, hn₂.1.2]
  refine ⟨hAut, fun j => xflag_map_of_frame hBf j, ?_, ?_⟩
  · have := hBf (Fin.last _)
    rwa [frame_last_sat, frame_last_sat] at this
  · have := iota_move (gS D) hn₁ hn₂ hm₁ hm₂ hf₁ hf₂ hA (beta_Xsp q.l1 q.l2) (hι D X Y u u' q.l1 q.l2 hr)
    rwa [show n₂ * m₂ * (q.l2.lin * q.l1.lin⁻¹) * 1 * m₁⁻¹ * n₁⁻¹ = n₂ * m₂ * (q.l2.lin * q.l1.lin⁻¹) * m₁⁻¹ * n₁⁻¹ by
      group]
end Formalism.L2.SG.Pf.FinXP
