-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G8.exists_perm_of_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:46:10.339725+00:00
-- url     : https://prove2.me/submissions/23870dac-f0a2-45b9-9383-d3a70e75a9e8

import Mathlib
import Definitions.hex_48.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibPNeZeroOfGenus
import Definitions.hex_8c.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsomFixOfExp
import Definitions.hex_d4.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsPermOfMin
import Theorems.hex_3a.hex_77.Thm_Formalism_L2_SG_Pf_G8_cntGe_eq
import Theorems.hex_bf.hex_d0.Thm_Formalism_L2_SG_Pf_G8_card_eq_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G8
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.G8
theorem _root_.solution {n : ℕ} (e e' : Fin n → ℕ) (H : ∀ j, ∑ i, min (e i) j = ∑ i, min (e' i) j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, e' (σ i) = e i := by
  classical
  have hc : ∀ v, (Finset.univ.filter fun i => e i = v).card =
      (Finset.univ.filter fun i => e' i = v).card := by
    intro v
    rw [card_eq_val, card_eq_val, cntGe_eq e e' H, cntGe_eq e e' H]
  refine ⟨Equiv.ofFiberEquiv (f := e) (g := e') fun v => Fintype.equivOfCardEq ?_,
    fun i => Equiv.ofFiberEquiv_map _ i⟩
  rw [Fintype.card_subtype, Fintype.card_subtype]
  convert hc v
end Formalism.L2.SG.Pf.G8
