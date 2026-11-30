-- Prove2me | solution 1 for GlobalTheory.InertiaEigenvalues.FreeHausdorff.isHausdorff_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:44.637233+00:00
-- url     : https://prove2.me/submissions/54df6a47-180a-4aa5-ba1f-295d224b4985

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FreeHausdorff
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.InertiaEigenvalues.FreeHausdorff
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] (I : Ideal R) [h : IsHausdorff I R] : IsHausdorff I M := by
  refine ⟨fun x hx => ?_⟩
  let b := Module.Free.chooseBasis R M
  refine b.ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine h.haus _ fun n => ?_
  have hxn : x ∈ I ^ n • (⊤ : Submodule R M) := by simpa using SModEq.sub_mem.1 (hx n)
  have hle : (I ^ n • (⊤ : Submodule R M)).map (b.coord i) ≤ I ^ n • (⊤ : Submodule R R) := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.smul_le.2 fun r hr m _ => ?_
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  have := hle (Submodule.mem_map_of_mem hxn)
  rw [SModEq.sub_mem, sub_zero]
  simpa using this
end GlobalTheory.InertiaEigenvalues.FreeHausdorff
