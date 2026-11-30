-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:52.235545+00:00
-- url     : https://prove2.me/submissions/7161774d-e591-4889-be2a-9bd1c3c56d1f

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_bd.hex_9f.Thm_GlobalTheory_PhiGam_Window_vv_coe
import Theorems.hex_e5.hex_cb.Thm_GlobalTheory_PhiGam_Window_mem_sh_iff
import Theorems.hex_4a.hex_9f.Thm_GlobalTheory_PhiGam_Window_coe_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution {N : Submodule k⟦X⟧ V} (hN : N.FG) :
    FiniteDimensional k ((N.restrictScalars k).map ((sh 1 N).restrictScalars k).mkQ) := by
  obtain ⟨s, hs⟩ := hN
  set Q := (sh 1 N).restrictScalars k with hQ
  have hle : (N.restrictScalars k).map Q.mkQ ≤ Submodule.span k (Q.mkQ '' (s : Set V)) := by
    rintro _ ⟨n, hn, rfl⟩
    have hn' : n ∈ Submodule.span k⟦X⟧ (s : Set V) := by rw [hs]; exact hn
    clear hn
    induction hn' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx ih =>
      have hxN : x ∈ N := by rw [← hs]; exact hx
      obtain ⟨c', hc'⟩ : (PowerSeries.X : k⟦X⟧) ∣ c - algebraMap k k⟦X⟧ (PowerSeries.constantCoeff c) := by
        rw [PowerSeries.X_dvd_iff]; simp
      have : Q.mkQ (c • x) = PowerSeries.constantCoeff c • Q.mkQ x := by
        rw [← map_smul]
        refine (Submodule.Quotient.eq _).mpr ?_
        refine mem_sh_iff.mpr ⟨c' • x, N.smul_mem _ hxN, ?_⟩
        rw [zpow_one, vv_coe, coe_smul_eq, smul_smul, ← hc', sub_smul, algebraMap_smul]
      rw [this]; exact Submodule.smul_mem _ _ ih
  haveI : FiniteDimensional k (Submodule.span k (Q.mkQ '' (s : Set V))) :=
    FiniteDimensional.span_of_finite k (s.finite_toSet.image _)
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.PhiGam.Window
