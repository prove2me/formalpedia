-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOrb.n0rel_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:41.193055+00:00
-- url     : https://prove2.me/submissions/baf0fb91-0d50-4685-833a-0b36c4b128b5

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_36.hex_a2.Thm_Formalism_L2_SG_Pf_TupOrb_rAct_map
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_SG_Pf_TupOrb_rAct_inj
import Theorems.hex_0a.hex_90.Thm_Formalism_L2_SG_Pf_TupOrb_n0rel_iff
import Theorems.hex_23.hex_c5.Thm_Formalism_L2_SG_Pf_TupOrb_flagStabilizer_conj_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.TupOrb
theorem _root_.solution {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ NLam Λ (lf D F0))
    {β : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E} (h0 : ∀ a c, a < c → β a c = 0)
    (h1 : ∀ a, β a a = 1) {a b a' b' : LFlag (VS D) D.R.rS T'}
    (ha : ∀ c, frame a' c = n (rAct β (frame a) c)) (hb : ∀ c, frame b' c = n (rAct β (frame b) c))
    (h : CntLocal.NilradicalFlagMoved F0 Λ a' b') : CntLocal.NilradicalFlagMoved F0 Λ a b := by
  rw [n0rel_iff] at h ⊢
  obtain ⟨k, hk, hkc⟩ := h
  refine ⟨n⁻¹ * k * n, flagStabilizer_conj_mem hn hk, ?_⟩
  have h2 : rAct β (fun c => (n⁻¹ * k * n) (frame a c)) = rAct β (frame b) := by
    rw [rAct_map]
    funext c
    show n.symm (k (n (rAct β (frame a) c))) = rAct β (frame b) c
    rw [← ha c, hkc c, hb c]
    exact n.symm_apply_apply _
  intro c
  exact congrFun (rAct_inj h0 h1 h2) c
end Formalism.L2.SG.Pf.TupOrb
