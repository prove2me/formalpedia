-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:01.348315+00:00
-- url     : https://prove2.me/submissions/c87582ad-16e1-4488-8545-1c891b42598b

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Theorems.hex_aa.hex_21.Thm_GlobalTheory_Mem_DivModel_li_comp
import Theorems.hex_01.hex_00.Thm_GlobalTheory_Mem_DivModel_exists_frame
import Theorems.hex_14.hex_54.Thm_GlobalTheory_Mem_DivModel_fco_li

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution {n : ℕ} (A : HLat K) (hA : ∀ v, IsUnit (A.X v).det) (b : Module.Basis (Fin n) K V)
    (ψ : V →ₗ[K] A.V) (hψ : Function.Injective ψ) :
    ∃ X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ, (∀ v, IsUnit (X v).det) ∧
      ∀ v x, Formalism.HermitianLatticesTheory.normAt b X v x = Formalism.HermitianLatticesTheory.normAt A.b A.X v (ψ x) := by
  have := fun v => exists_frame v b ((fco A.b A.X v).comp ψ)
    (li_comp v.embedding (fco A.b A.X v) A.b (fco_li A.b A.X v (hA v)) ψ hψ b)
  choose X hX hn using this
  refine ⟨X, hX, fun v x => (hn v x).trans ?_⟩
  rw [EuclideanSpace.norm_eq]; rfl
end GlobalTheory.Mem.DivModel
