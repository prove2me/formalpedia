-- Prove2me | solution 1 for GlobalTheory.SWInt.Model.secSpace_bot_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:38.293745+00:00
-- url     : https://prove2.me/submissions/689ea7b7-74a7-466d-84a9-ffa4a64074fc

import Mathlib
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_71.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecSpaceBotNeBot
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_d3.hex_73.Thm_GlobalTheory_SWInt_mem_secSpace
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_SchANonzero_exists_mem_schA_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt GlobalTheory.SWInt.Model
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
omit [NumberField E]
namespace GlobalTheory.SWInt.Model
theorem _root_.solution {JV : Matrix (Fin m) (Fin m) E} {κ : Type} [Fintype κ]
    (om : UA σ JV × UA σ J₂ →* Module.End ℂ ((κ → AF F) → ℂ)) : secSpace om ⊥ ≠ ⊥ := by
  obtain ⟨φ, h, h0⟩ := GlobalTheory.SchANonzero.exists_mem_schA_ne_zero F κ
  refine (Submodule.ne_bot_iff _).2 ⟨_, mem_secSpace.2 ⟨φ, h, (kFin_iff om ⊥ φ).2 ⟨ℂ ∙ φ, inferInstance, fun k hk => ?_⟩, rfl⟩,
    fun e => h0 ?_⟩
  · rw [Subgroup.mem_bot.1 hk, Prod.mk_one_one, map_one]; exact Submodule.mem_span_singleton_self φ
  · have := congrFun e 1
    rwa [Prod.mk_one_one, map_one] at this
end GlobalTheory.SWInt.Model
