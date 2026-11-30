-- Prove2me | solution 1 for GlobalTheory.PhiGam.PolarCount.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:40:05.327703+00:00
-- url     : https://prove2.me/submissions/24fe6252-a187-44b1-9de9-480e20d20002

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMemStatement
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRank
import Theorems.hex_aa.hex_b5.Thm_GlobalTheory_PhiGam_PolarCount_rank_nullity
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_PhiGam_PolarCount_finrank_quot
import Theorems.hex_6f.hex_15.Thm_GlobalTheory_PhiGam_GmultAdd_finrank_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarCount
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {U : Type} [AddCommGroup U] [Module k U]
namespace GlobalTheory.PhiGam.PolarCount
theorem _root_.solution (T : Module.End k U) (F L N Z S S' : Submodule k U) [FiniteDimensional k S]
    [FiniteDimensional k S'] (hLN : L ≤ N) (hNF : N ≤ F) (hTL : L ≤ L.comap T) (hF' : F ≤ S' ⊔ L)
    (hF : F ≤ S ⊔ F.map T ⊔ L) (he : ∀ x ∈ N, (∃ m : ℕ, (T ^ m) x ∈ L) → T x ∈ L)
    (hZ : ∀ x ∈ Z, x ∈ F ∧ T x ∈ L) :
    finrank k (↥Z ⧸ N.submoduleOf Z) + gmult T N L 0 ≤ finrank k S := by
  unfold gmult
  rw [finrank_quot, finrank_quot]
  rw [map_zero (algebraMap k (Module.End k U)), sub_zero]
  set Tb : (U ⧸ L) →ₗ[k] (U ⧸ L) := L.mapQ L T hTL with hTb
  set h : (U ⧸ L) →ₗ[k] (U ⧸ N) := Submodule.factor hLN with hh
  set Fb := F.map L.mkQ with hFb
  have hL0 : L.map L.mkQ = ⊥ := by simp
  have hfin : FiniteDimensional k Fb := by
    have : Fb ≤ S'.map L.mkQ := by
      have := Submodule.map_mono (f := L.mkQ) hF'
      rwa [Submodule.map_sup, hL0, sup_bot_eq] at this
    exact Submodule.finiteDimensional_of_le this
  set Kb : Submodule k (U ⧸ L) := Fb ⊓ LinearMap.ker Tb with hKb
  have hKfin : FiniteDimensional k Kb := Submodule.finiteDimensional_of_le inf_le_left
  have h1 := rank_nullity Fb Tb
  rw [← hKb] at h1
  have h2 : Fb ≤ S.map L.mkQ ⊔ Fb.map Tb := by
    have := Submodule.map_mono (f := L.mkQ) hF
    rw [Submodule.map_sup, hL0, sup_bot_eq, Submodule.map_sup] at this
    refine this.trans (sup_le_sup_left ?_ _)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨L.mkQ x, ⟨x, hx, rfl⟩, rfl⟩
  have h3 := Submodule.finrank_mono h2
  have h4 := Submodule.finrank_add_le_finrank_add_finrank (S.map L.mkQ) (Fb.map Tb)
  have h5 := Submodule.finrank_map_le L.mkQ S
  have h6 := rank_nullity Kb h
  have hmem : ∀ x ∈ F, T x ∈ L → L.mkQ x ∈ Kb := by
    intro x hx hT
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    show L.mkQ (T x) = 0
    simpa using hT
  have h7 : Z.map N.mkQ ≤ Kb.map h := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨L.mkQ x, hmem x (hZ x hx).1 (hZ x hx).2, rfl⟩
  have h8 : (N ⊓ ⨆ m : ℕ, L.comap (T ^ m)).map L.mkQ ≤ Kb ⊓ LinearMap.ker h := by
    rintro _ ⟨x, ⟨hxN, hx⟩, rfl⟩
    refine ⟨hmem x (hNF hxN) (he x hxN ?_), ?_⟩
    · have hmono : Monotone (fun m : ℕ => L.comap (T ^ m)) := by
        refine monotone_nat_of_le_succ fun m y hy => ?_
        show (T ^ (m + 1)) y ∈ L
        rw [pow_succ']
        exact hTL hy
      exact (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hx
    · show N.mkQ x = 0
      simpa using hxN
  have h9 := Submodule.finrank_mono h7
  have h10 := Submodule.finrank_mono h8
  omega
end GlobalTheory.PhiGam.PolarCount
