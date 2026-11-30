-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:54.552466+00:00
-- url     : https://prove2.me/submissions/8258dcbd-aeae-4646-ac2f-f57651d05c80

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_61.hex_23.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNatLin
import Theorems.hex_28.hex_3b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExists
import Theorems.hex_ab.hex_cc.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordFactFin
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}, OrdAdm M I → (∀ k : ℕ, Finite (M ⧸ (I ^ k • ⊤ : Submodule R M))) → ∀ (U e : Module.End R M), IsFactLim I U e ↔ e = ordProj I U := by
  intro R _ M _ _ I h hf U e
  haveI := h.complete
  have h1 : IsFactLim I U (ordProj I U) := by
    intro k
    haveI := hf k
    let Uk : Module.End R (M ⧸ (I ^ k • ⊤ : Submodule R M)) :=
      Submodule.mapQ _ _ U fun x hx => map_mem_smul_top U _ hx
    haveI : IsHausdorff I (M ⧸ (I ^ k • ⊤ : Submodule R M)) := ⟨fun x hx => by
      have h0 := hx k
      rw [SModEq.zero, ← Submodule.range_mkQ, LinearMap.range_eq_map, ← Submodule.map_smul''] at h0
      obtain ⟨y, hy, rfl⟩ := h0
      exact (Submodule.Quotient.mk_eq_zero _).2 hy⟩
    obtain ⟨N, hN⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFactFin Uk
    refine ⟨N, fun j hj x => ?_⟩
    have := LinearMap.congr_fun (UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin (UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists h U).1 (hN j hj I)
      (Submodule.mkQ _) (fun _ => rfl)) x
    simp only [LinearMap.comp_apply] at this
    rw [← pow_intertwine (A' := R) (U := U) (U' := Uk) (f := Submodule.mkQ _) (fun _ => rfl)] at this
    exact (Submodule.Quotient.eq _).1 this.symm
  refine ⟨fun h2 => ?_, fun h2 => h2 ▸ h1⟩
  ext x
  refine sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun k => ?_)
  obtain ⟨N, hN⟩ := h1 k
  obtain ⟨N', hN'⟩ := h2 k
  rw [SModEq.zero]
  have := sub_mem (hN (N + N') (by omega) x) (hN' (N + N') (by omega) x)
  rwa [sub_sub_sub_cancel_left] at this
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
