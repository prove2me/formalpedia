-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:23.036845+00:00
-- url     : https://prove2.me/submissions/8ed9e47e-ec71-45ee-9643-4cb77ee81445

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_61.hex_23.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNatLin
import Theorems.hex_28.hex_3b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExists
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
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}, OrdAdm M I → OrdAdm N I → ∀ {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N) (hf : ∀ x, f (U x) = V (f x)), Function.Surjective f → Function.Surjective (ordMap (A' := R) f hf) ∧ ∀ J : Ideal R, LinearMap.ker f = J • ⊤ → LinearMap.ker (ordMap (A' := R) f hf) = J • ⊤ := by
  intro R _ M _ _ N _ _ I hM hN U V f hf hs
  haveI := hN.complete
  obtain ⟨a1, a2, -, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists hM U
  obtain ⟨b1, b2, -, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists hN V
  have hn := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin a1 b1 f hf
  constructor
  · intro y
    obtain ⟨x, hx'⟩ := hs y
    refine ⟨⟨ordProj I U x, a2.le ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    obtain ⟨z, hz⟩ := b2.ge y.2
    have := LinearMap.congr_fun hn x
    simp only [LinearMap.comp_apply] at this
    rw [coe_ordMap, this, hx', ← hz]
    exact LinearMap.congr_fun b1.idem.eq z
  · intro J hJ
    let p : M →ₗ[R] ordPart U := LinearMap.codRestrict _ (ordProj I U) fun x => a2.le ⟨x, rfl⟩
    apply le_antisymm
    · intro x hx
      have h1 : (x : M) ∈ (J • ⊤ : Submodule R M) := by
        rw [← hJ]; exact congrArg Subtype.val (LinearMap.mem_ker.1 hx)
      have h2 : p x = x := by
        obtain ⟨z, hz⟩ := a2.ge x.2
        refine Subtype.ext ?_
        show ordProj I U x = x
        rw [← hz]; exact LinearMap.congr_fun a1.idem.eq z
      rw [← h2]; exact map_mem_smul_top p J h1
    · intro x hx
      have h1 := map_mem_smul_top (ordPart U).subtype J hx
      rw [← hJ] at h1
      exact Subtype.ext h1
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
