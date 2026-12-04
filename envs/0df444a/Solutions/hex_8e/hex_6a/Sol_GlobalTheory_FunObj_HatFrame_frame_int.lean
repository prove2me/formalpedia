-- Prove2me | solution 1 for GlobalTheory.FunObj.HatFrame.frame_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:17.106531+00:00
-- url     : https://prove2.me/submissions/73453cb5-1938-4f7e-af20-478673acf2e3

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_1e.hex_23.Thm_GlobalTheory_FunObj_HatFrame_map_mulVec_hat
import Theorems.hex_62.hex_09.Thm_GlobalTheory_FunObj_HatFrame_col_mem_hat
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
    {β : GL (Fin n) 𝒜} {β' : GL (Fin m) 𝒜} (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ')
    {x : Matrix (Fin m) (Fin n) E} (hx : ∀ y ∈ Λ, x *ᵥ y ∈ Λ') (i : Fin m) (j : Fin n) :
    HMul.hMul (HMul.hMul (β'⁻¹).val (x.map ι)) β.val i j ∈ 𝒮 := by
  have h := (hβ' _).1 (map_mulVec_hat hx (col_mem_hat hβ j)) i
  rwa [mulVec_mulVec, mulVec_mulVec, mulVec_single_one] at h
end GlobalTheory.FunObj.HatFrame
