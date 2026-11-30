-- Prove2me | solution 1 for GlobalTheory.Ker.Mov.onto_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:00:38.329147+00:00
-- url     : https://prove2.me/submissions/8817959e-d74c-4b7c-aa67-d62c4d496725

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Ker_Mov_into_of_fv
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_Ker_Mov_onto_iff
import Theorems.hex_8d.hex_94.Thm_GlobalTheory_Ker_Mov_map_mulVec_fv
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mov
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate GlobalTheory.SW
open scoped TensorProduct Matrix nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Ker.Mov
theorem _root_.solution (g : GL (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) :
    Onto F ((g : Matrix (Fin n) (Fin n) E).map fun c => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] c : RA F E))
      L (mapL g L) := by
  have hm : ((g : Matrix (Fin n) (Fin n) E).map fun c => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] c : RA F E)) *
      (((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map
        fun c => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] c : RA F E)) = 1 := by
    have := Matrix.map_mul (L := (g : Matrix (Fin n) (Fin n) E))
      (M := ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))
      (f := (Algebra.TensorProduct.includeRight : E →ₐ[F] RA F E).toRingHom)
    rw [Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this.symm
  refine (onto_iff hm).2 ⟨into_of_fv fun x hx => ?_, into_of_fv ?_⟩
  · rw [map_mulVec_fv]
    exact fv_mem_hat ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [map_mulVec_fv]
    refine fv_mem_hat ?_
    change ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ ((g : Matrix (Fin n) (Fin n) E) *ᵥ x) ∈ L
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
end GlobalTheory.Ker.Mov
