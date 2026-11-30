-- Prove2me | solution 1 for GlobalTheory.St.G.Inter.hat_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:27:18.00741+00:00
-- url     : https://prove2.me/submissions/2e9354c1-5365-4a61-b98a-c7723a8df970

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
import Theorems.hex_ef.hex_32.Thm_GlobalTheory_St_G_Inter_exists_smul_mem
import Theorems.hex_bd.hex_a6.Thm_GlobalTheory_St_G_Inter_exists_retraction
import Theorems.hex_ea.hex_98.Thm_GlobalTheory_St_G_Inter_mulVec_mem_latS
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Inter
namespace GlobalTheory.St.G.Inter
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n k : ℕ) (Q : Matrix (Fin n) (Fin k) E), Function.Injective Q.mulVec → ∀ (L : Submodule (𝓞 E) (Fin n → E)), IsLat L → IsLat (L.comap (Q.mulVecLin.restrictScalars (𝓞 E))) ∧ ∀ x : Fin k → E ⊗[F] Ad F, x ∈ hat F (L.comap (Q.mulVecLin.restrictScalars (𝓞 E))) ↔ (Q.map (inclE (F := F) (Ad F))) *ᵥ x ∈ hat F L := by
  intro F E _ _ _ _ _ n k Q hQ L hL
  obtain ⟨hLf, hLs⟩ := hL
  have := hLf
  set L' := L.comap (Q.mulVecLin.restrictScalars (𝓞 E)) with hL'
  have hmem : ∀ y, y ∈ L' ↔ Q *ᵥ y ∈ L := fun y => Iff.rfl
  refine ⟨(show Module.Finite (𝓞 E) L' ∧ Submodule.span E (L' : Set (Fin k → E)) = ⊤ from ⟨?_, ?_⟩), ?_⟩
  · let f : L' →ₗ[𝓞 E] L :=
      ((Q.mulVecLin.restrictScalars (𝓞 E)).domRestrict L').codRestrict L (fun y => y.2)
    refine Module.Finite.of_injective f (fun y₁ y₂ h => ?_)
    apply Subtype.ext
    apply hQ
    exact congrArg Subtype.val h
  · refine eq_top_iff.2 (fun y _ => ?_)
    obtain ⟨a, ha⟩ := exists_smul_mem (K := E) L hLs (Q *ᵥ y)
    have hay : (a : 𝓞 E) • y ∈ L' := by
      rw [hmem, Matrix.mulVec_smul]
      exact ha
    have hne : algebraMap (𝓞 E) E a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
    have hy : y = (algebraMap (𝓞 E) E a)⁻¹ • ((a : 𝓞 E) • y) := by
      rw [← algebraMap_smul E (a : 𝓞 E) y, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hay)
  · intro x
    constructor
    · intro hx
      exact mulVec_mem_latS (F := F) (Ad F) (OAd F E) Q L' L (fun y hy => hy) x hx
    · intro hx
      obtain ⟨T, hT1, hT2⟩ := exists_retraction (O := 𝓞 E) (K := E) Q.mulVecLin hQ L hLs
      set R' := LinearMap.toMatrix' T with hR'
      have hRQ : R' * Q = 1 := by
        have h1 : T ∘ₗ Q.mulVecLin = LinearMap.id := LinearMap.ext hT1
        have h2 := congrArg LinearMap.toMatrix' h1
        rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
          LinearMap.toMatrix'_toLin'] at h2
      have hR : ∀ y ∈ L, R' *ᵥ y ∈ L' := fun y hy => by
        rw [hmem, hR', LinearMap.toMatrix'_mulVec]
        exact hT2 y hy
      have hx' := mulVec_mem_latS (F := F) (Ad F) (OAd F E) R' L L' hR _ hx
      rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hRQ, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.one_mulVec] at hx'
end GlobalTheory.St.G.Inter
