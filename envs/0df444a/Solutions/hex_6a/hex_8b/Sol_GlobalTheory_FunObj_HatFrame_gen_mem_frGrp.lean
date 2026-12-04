-- Prove2me | solution 1 for GlobalTheory.FunObj.HatFrame.gen_mem_frGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:49.738373+00:00
-- url     : https://prove2.me/submissions/e3c3420d-2943-4221-b8e0-41f6455395ab

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_8e.hex_6a.Thm_GlobalTheory_FunObj_HatFrame_frame_int
import Theorems.hex_e7.hex_a6.Thm_GlobalTheory_FunObj_HatFrame_smul_mem_frGrp
import Theorems.hex_96.hex_9b.Thm_GlobalTheory_FunObj_HatFrame_gen_smul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.DIV GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => Formalism.L2.Herm.intAf F E
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.FunObj.HatFrame
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin n → E)} {Λ' : Submodule (𝓞 E) (Fin m → E)}
    {β : GL (Fin n) 𝒜} {β' : GL (Fin m) 𝒜} (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ') {𝔪 : Ideal (𝓞 E)}
    {α : FiniteAdeleRing (𝓞 F) F} (hα : α ∈ intAd F) {a : 𝓞 E} (ha : a ∈ 𝔪) {x : Matrix (Fin m) (Fin n) E}
    (hx : ∀ y ∈ Λ, x *ᵥ y ∈ Λ') :
    (Matrix.of fun i j => (a • x) i j ⊗ₜ[F] α : Matrix (Fin m) (Fin n) 𝒜) ∈ frGrp β β' (idS F 𝔪) := by
  have hα' : (1 : E) ⊗ₜ[F] α ∈ 𝒮 := Subring.subset_closure (Or.inr ⟨⟨α, hα⟩, rfl⟩)
  have h1 : oToS F E a ∈ idS F 𝔪 := Ideal.mem_map_of_mem _ ha
  have h3 : oToS F E a * (⟨_, hα'⟩ : 𝒮) ∈ idS F 𝔪 := Ideal.mul_mem_right _ _ h1
  have h2 := smul_mem_frGrp β β' h3 (w := x.map ι) (fun i j => frame_int hβ hβ' hx i j)
  rw [Subring.coe_mul] at h2
  rw [gen_smul]
  exact h2
end GlobalTheory.FunObj.HatFrame
