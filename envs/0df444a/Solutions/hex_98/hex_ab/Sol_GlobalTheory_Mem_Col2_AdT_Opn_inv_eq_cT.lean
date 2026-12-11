-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.Opn.inv_eq_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:57:57.552352+00:00
-- url     : https://prove2.me/submissions/ec3f6baf-f3f3-4f56-a153-5ac4fd6bb6b2

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.Opn
open scoped TensorProduct
open Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.Mem.Col2.AdT.Opn
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} {u : GL (Fin n) 𝒜} (hu : u ∈ UPts σ (1 : Matrix (Fin n) (Fin n) E) 𝔸) :
    ((u⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) =
      1 + cT (sigR σ 𝔸) ((u : Matrix (Fin n) (Fin n) 𝒜) - 1) := by
  have h : cT (sigR σ 𝔸) (u : Matrix (Fin n) (Fin n) 𝒜) *
      ((1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) 𝔸)) * (u : Matrix (Fin n) (Fin n) 𝒜) =
      (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) 𝔸) := hu
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h
  have e : 1 + cT (sigR σ 𝔸) ((u : Matrix (Fin n) (Fin n) 𝒜) - 1) = cT (sigR σ 𝔸) (u : Matrix (Fin n) (Fin n) 𝒜) := by
    unfold cT
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_sub, Matrix.transpose_one,
      add_sub_cancel]
  rw [e]
  calc ((u⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜)
      = (cT (sigR σ 𝔸) (u : Matrix (Fin n) (Fin n) 𝒜) * (u : Matrix (Fin n) (Fin n) 𝒜)) *
          ((u⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
end GlobalTheory.Mem.Col2.AdT.Opn
