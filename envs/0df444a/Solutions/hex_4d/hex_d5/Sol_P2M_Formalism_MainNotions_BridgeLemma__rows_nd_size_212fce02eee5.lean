-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:51.980305+00:00
-- url     : https://prove2.me/submissions/05648576-c4f0-4d3c-841c-e97b4f540538

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_e0.hex_b6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_f_pos_d5b4e3e348a0
import Theorems.hex_a6.hex_9d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_P_one_le_2612578d043a
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_90.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
import Theorems.hex_a2.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_inv_c44b14a999b6
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_c2.hex_86.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeSum_ac98f0a2f2a6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (𝒵 : Finset (GramM D))
    (h𝒵 : ∀ Z ∈ 𝒵, wordPairGramGood X u u' large₂ c Z) :
    ∑ Z ∈ 𝒵, sizeZ D large₂.sc.b Ch Z ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) ≤ rows_Phi D large₂ c Ch := by
  have hrd := d_rdE_pos h.hH.1
  have hb2 := d_two_le_b D large₂
  refine rows_sizeSum X h.hE hrd (rows_f_pos D) 𝒵 (fun Z => sizeZ D large₂.sc.b Ch Z) (fun Z _ => rows_one_le_sizeZ _ _ _)
    (rows_P D large₂ c Ch) (rows_P_one_le D large₂ c Ch) ?_ ?_ _ le_rfl
  · intro Z hZ; obtain ⟨t, hG, hr, hEq, _⟩ := h𝒵 Z hZ; exact ⟨t, hG, hr, hEq⟩
  · intro Z hZ j I J hdet
    obtain ⟨t, hG, hr, hEq, hred⟩ := h𝒵 Z hZ
    refine (hred j I J hdet).trans ?_
    rw [← rows_HHZ_inv hEq]
    exact rows_HHZ_cmp hrd (by linarith) c Ch Z
end Formalism.MainNotions.BridgeLemma₂
