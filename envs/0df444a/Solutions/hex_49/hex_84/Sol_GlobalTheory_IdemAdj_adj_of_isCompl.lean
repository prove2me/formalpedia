-- Prove2me | solution 1 for GlobalTheory.IdemAdj.adj_of_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:56:21.121487+00:00
-- url     : https://prove2.me/submissions/f4de304f-4944-4011-8349-2456b5bcd00d

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
import Definitions.hex_ba.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfiniteStatement
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSemisimpleOfLocallyFiniteCompactGroupStatement
import Definitions.hex_90.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplementWithoutCommonIrreducibleTypesStatement
import Definitions.hex_87.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsComplOrthogonalOfNoCommonIrreducibleTypesStatement
import Definitions.hex_6a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTypeClosurePreservedByArchCompactIntertwStatement
import Definitions.hex_3a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdempotentFiniteRankAdjointCuspidal
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.PRep GlobalTheory.Published
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.IdemAdj
theorem _root_.solution {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) {X Y : Submodule ℂ V} {X' Y' : Submodule ℂ V'} (h : IsCompl X Y) (h' : IsCompl X' Y')
    (h1 : ∀ y ∈ Y, ∀ x' ∈ X', B y x' = 0) (h2 : ∀ x ∈ X, ∀ y' ∈ Y', B x y' = 0) (φ : V) (ψ : V') :
    B (X.projection Y h φ) ψ = B φ (X'.projection Y' h' ψ) := by
  have eφ := Submodule.projection_add_projection_eq_self h φ
  have eψ := Submodule.projection_add_projection_eq_self h' ψ
  have m1 := h2 _ (Submodule.projection_apply_mem h φ) _ (Submodule.projection_apply_mem h'.symm ψ)
  have m2 := h1 _ (Submodule.projection_apply_mem h.symm φ) _ (Submodule.projection_apply_mem h' ψ)
  calc B (X.projection Y h φ) ψ = B (X.projection Y h φ) (X'.projection Y' h' ψ + Y'.projection X' h'.symm ψ) := by
        rw [eψ]
    _ = B (X.projection Y h φ + Y.projection X h.symm φ) (X'.projection Y' h' ψ) := by
        rw [map_add, map_add, LinearMap.add_apply, m1, m2]
    _ = _ := by rw [eφ]
end GlobalTheory.IdemAdj
