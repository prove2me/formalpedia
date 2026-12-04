-- Prove2me | solution 1 for GlobalTheory.Mem.RowSides.exists_equiv_of_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:43.446437+00:00
-- url     : https://prove2.me/submissions/ce9a3f7a-ccdb-4d01-be48-fe981e2c7a60

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunIffRowSlopeBound
import Definitions.hex_1c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfRangeEq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
variable {K : Type} [Field K] {σ : K →+* ℂ} {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.Mem.RowSides
theorem _root_.solution [AddCommGroup V] [Module K V] (f : U →ₛₗ[σ] W) (g : V →ₛₗ[σ] W)
    (hf : Function.Injective f) (hg : Function.Injective g) (h : Set.range g = Set.range f) :
    ∃ e : U ≃ₗ[K] V, ∀ u, g (e u) = f u := by
  have h1 : ∀ u, ∃ v, g v = f u := fun u => by
    have : f u ∈ Set.range g := h ▸ ⟨u, rfl⟩
    exact this
  choose j hj using h1
  let jl : U →ₗ[K] V :=
    { toFun := j
      map_add' := fun x y => hg (by rw [map_add, hj, hj, hj, map_add])
      map_smul' := fun a x => hg (by rw [RingHom.id_apply, map_smulₛₗ, hj, hj, map_smulₛₗ]) }
  refine ⟨LinearEquiv.ofBijective jl ⟨fun x y hxy => hf ?_, fun v => ?_⟩, hj⟩
  · rw [← hj, ← hj]; exact congrArg g hxy
  · obtain ⟨u, hu⟩ : g v ∈ Set.range f := h ▸ ⟨v, rfl⟩
    exact ⟨u, hg ((hj u).trans hu)⟩
end GlobalTheory.Mem.RowSides
