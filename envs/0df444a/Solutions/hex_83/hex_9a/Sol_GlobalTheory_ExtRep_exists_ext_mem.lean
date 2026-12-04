-- Prove2me | solution 1 for GlobalTheory.ExtRep.exists_ext_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:48.507832+00:00
-- url     : https://prove2.me/submissions/43ff5d79-11ea-4014-8a72-7f9edd0adc7a

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
import Theorems.hex_1b.hex_ec.Thm_GlobalTheory_ExtRep_exists_proj_comm
import Theorems.hex_57.hex_78.Thm_GlobalTheory_ExtRep_isWtOn_proj
import Theorems.hex_6f.hex_82.Thm_GlobalTheory_ExtRep_exists_not_orth
import Theorems.hex_5c.hex_15.Thm_Formalism_IndefR_FWT_eps_revNeg
import Theorems.hex_7a.hex_00.Thm_Formalism_IndefR_FWT_isWtOn_perm
import Theorems.hex_e6.hex_5d.Thm_Formalism_IndefR_FWT_kset_uj
import Theorems.hex_ed.hex_58.Thm_Formalism_IndefR_FWT_pM_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f7.hex_99.Thm_GlobalTheory_LowKProj_apply_mem
import Theorems.hex_70.hex_bd.Thm_GlobalTheory_LowKProj_fix_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.ExtRep
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {lam : Fin n → ℝ} (U : Submodule ℂ H)
    [FiniteDimensional ℂ U] (hU : IsKStableOn ε σ U) (hle : U ≤ lowKSub ε lam σ) {x : H} (hx : x ∈ U)
    (h0 : x ≠ 0) : ∃ u ∈ U, u ≠ 0 ∧
      IsWtOn (Formalism.REAL.Kset ε) σ (fun a => Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a)) u := by
  obtain ⟨S, hS, s, hs, hne⟩ := exists_not_orth (hle hx) h0
  obtain ⟨E, hE, hc⟩ := exists_proj_comm hσ U hU
  have hst : IsKStableOn ε σ (S ⊓ LinearMap.ker (E : H →ₗ[ℂ] H)) := by
    intro k hk w hw
    refine ⟨hS.2.1 k hk w hw.1, ?_⟩
    have h1 : E w = 0 := hw.2
    show E (σ k w) = 0
    rw [hc k hk, h1, map_zero]
  have hbot : S ⊓ LinearMap.ker (E : H →ₗ[ℂ] H) = ⊥ := by
    rcases hS.2.2.1 _ inf_le_left hst with h | h
    · exact h
    · exfalso
      apply hne
      have h1 : s ∈ S ⊓ LinearMap.ker (E : H →ₗ[ℂ] H) := by rw [h]; exact hs
      have h2 : E s = 0 := h1.2
      rw [← GlobalTheory.LowKProj.fix_of_mem hE x hx, hE.2.1, h2, inner_zero_right]
  obtain ⟨w, hwS, hw0, hw⟩ := hS.2.2.2.1
  have hK := pM_mem (revNeg ε) (eps_revNeg ε)
  have hn : ‖σ (pM (revNeg ε)) w‖ = ‖w‖ := hσ.2.1 _ (kset_uj hK) w
  refine ⟨E (σ (pM (revNeg ε)) w), GlobalTheory.LowKProj.apply_mem hE _, fun h => hw0 ?_,
    isWtOn_proj hc (isWtOn_perm hσ _ (eps_revNeg ε) hw)⟩
  have h1 : σ (pM (revNeg ε)) w ∈ S ⊓ LinearMap.ker (E : H →ₗ[ℂ] H) := ⟨hS.2.1 _ hK w hwS, h⟩
  rw [hbot, Submodule.mem_bot] at h1
  rw [h1, norm_zero] at hn
  exact norm_eq_zero.1 hn.symm
end GlobalTheory.ExtRep
