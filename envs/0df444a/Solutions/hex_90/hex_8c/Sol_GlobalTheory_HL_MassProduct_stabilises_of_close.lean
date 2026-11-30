-- Prove2me | solution 1 for GlobalTheory.HL.MassProduct.stabilises_of_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:38:20.548476+00:00
-- url     : https://prove2.me/submissions/f9cfaefa-0f20-4569-b02f-c64ee743a14b

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_71.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolume
import Definitions.hex_41.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproxStabStatement
import Definitions.hex_83.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexComapPairOfDenseImageStatement
import Definitions.hex_f6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeRelIndexPiUnivEqFinprodStatement
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeUniqueTermAlmostAllPlacesStatement
import Definitions.hex_fb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeMassEqFinprodLocal
import Theorems.hex_fa.hex_93.Thm_GlobalTheory_HL_MassProduct_uniformiser_mem_jacobson
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_0c.Thm_GlobalTheory_HL_FrameClass_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MassProduct
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E)
namespace GlobalTheory.HL.MassProduct
theorem _root_.solution {n : ℕ} (Λ : Submodule L.O (Fin n → E)) (hΛ : Λ.FG) (ϖ : 𝒪[F])
    (h : Irreducible ϖ) (m : (Fin n → E) ≃ₗ[E] (Fin n → E))
    (hm : ∀ x ∈ Λ, ∃ y ∈ Λ, m x - x = algebraMap F E (ϖ : F) • y) :
    m ∈ MulAction.stabilizer ((Fin n → E) ≃ₗ[E] (Fin n → E)) Λ := by
  have hO : algebraMap F E (ϖ : F) ∈ L.O := (L.O_def _).2 (by
    have : IsIntegral 𝒪[F] (algebraMap 𝒪[F] E ϖ) := isIntegral_algebraMap
    exact this)
  let w : L.O := ⟨_, hO⟩
  have hw : w ∈ (⊥ : Ideal L.O).jacobson := uniformiser_mem_jacobson L ϖ h w rfl
  have hle : m • Λ ≤ Λ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := hm x hx
    have : m x = x + w • y := by
      rw [eq_add_of_sub_eq' e]
      rfl
    change m x ∈ Λ
    rw [this]
    exact Λ.add_mem hx (Λ.smul_mem w hy)
  have hge : Λ ≤ m • Λ := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {w}) hΛ
      ((Ideal.span_singleton_le_iff_mem _).2 hw) ?_
    intro x hx
    obtain ⟨y, hy, e⟩ := hm x hx
    have hx' : x = m x - w • y := by
      have : m x = x + w • y := by
        rw [eq_add_of_sub_eq' e]
        rfl
      rw [this]; abel
    rw [hx']
    refine Submodule.sub_mem_sup ?_ ?_
    · exact Submodule.smul_mem_pointwise_smul x m Λ hx
    · exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self w) hy
  exact MulAction.mem_stabilizer_iff.2 (le_antisymm hle hge)
end GlobalTheory.HL.MassProduct
