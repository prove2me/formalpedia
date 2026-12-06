-- Prove2me | solution 1 for GlobalTheory.Mem.RowSides.map_goodForm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:45.264912+00:00
-- url     : https://prove2.me/submissions/b19fc3aa-7f6f-41a9-84aa-9ce8924be2b9

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunIffRowSlopeBound
import Definitions.hex_1c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfRangeEq
import Theorems.hex_4f.hex_1a.Thm_Formalism_L2_DIV_BlockDat_Pq_orth
import Theorems.hex_c2.hex_8c.Thm_GlobalTheory_Mem_RowSides_csum_perp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField IsDedekindDomain Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.BasicNotions
open scoped Matrix InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowSides
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
variable {B ℓ} {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s) (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ)
include hv0 h hX
theorem solution {Z : Submodule K B.S.Forms} (hZ : ∀ g, ∀ z ∈ Z, B.r g z ∈ Z) {σ : K →+* ℂ} {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (j : B.S.Forms →ₛₗ[σ] H) (hj : ∀ f g, ⟪j f, j g⟫_ℂ = σ (B.S.csum f g)) (Θ : H →ₗ[ℂ] E)
    (hΘ : Submodule.span ℂ (j '' (Z : Set B.S.Forms)) = LinearMap.range (LinearMap.adjoint Θ)) (u : Fin (B.nV ℓ) → K) :
    Θ (j (goodForm B ℓ u)) = Θ (j (B.toF ℓ Z ((B.Pq ℓ Z).mulVec u))) := by
  set u' := u - (B.zE ℓ Z).mulVec ((B.Pq ℓ Z).mulVec u) with hu'
  have hu0 : (B.Pq ℓ Z).mulVec u' = 0 := by
    rw [hu', Matrix.mulVec_sub, Matrix.mulVec_mulVec _ (B.Pq ℓ Z), (BlockDat.Pq_orth hv0 h hX).1, Matrix.one_mulVec, sub_self]
  have h0 : Θ (j (goodForm B ℓ u')) = 0 := by
    have hm : LinearMap.adjoint Θ (Θ (j (goodForm B ℓ u'))) ∈ Submodule.span ℂ (j '' (Z : Set B.S.Forms)) := by
      rw [hΘ]; exact ⟨_, rfl⟩
    have hle : Submodule.span ℂ (j '' (Z : Set B.S.Forms)) ≤ (ℂ ∙ j (goodForm B ℓ u'))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, hj, csum_perp hv0 h hX hZ hz hu0, map_zero]
    have := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hm)
    rw [LinearMap.adjoint_inner_left] at this
    exact inner_self_eq_zero.1 this
  rw [hu', map_sub, map_sub, map_sub, sub_eq_zero] at h0
  exact h0
