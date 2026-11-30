-- Prove2me | solution 1 for GlobalTheory.OverCompare.IsFrame.mem_stabGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:45:26.869982+00:00
-- url     : https://prove2.me/submissions/2eb7c3c4-dd6b-4fdb-ae2c-13d8177ef740

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_78.hex_16.Thm_GlobalTheory_OverCompare_mul_inv_mulVec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_5e.Thm_Formalism_UG_P_stabilizer_standard_lattice
import Theorems.hex_8a.hex_72.Thm_P2M_Formalism_UG_P_mem_stdLat_iff__3723b4f8990e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.OverCompare
namespace IsFrame
theorem _root_.solution {Λ : Submodule O (n → K)} {b : GL n K} (h : IsFrame Λ b)
    (g : GL n K) : g ∈ stabGL Λ ↔ b⁻¹ * g * b ∈ (bc (n := n) (algebraMap O K)).range := by
  rw [← Formalism.UG.P.stabilizer_standard_lattice K O n Subtype.val_injective]
  have hs : ∀ y : n → K, y ∈ stdLat (n := n) (A := K) O ↔ (b : Matrix n n K) *ᵥ y ∈ Λ := by
    intro y
    rw [Formalism.UG.P.mem_stdLat_iff', h y]
    exact forall_congr' fun i => ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y i, hy⟩, rfl⟩⟩
  have e : ∀ y : n → K, (b : Matrix n n K) *ᵥ (((b⁻¹ * g * b : GL n K) : Matrix n n K) *ᵥ y) =
      (g : Matrix n n K) *ᵥ ((b : Matrix n n K) *ᵥ y) := by
    intro y
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mul_inv_mulVec]
  constructor
  · intro hg y
    rw [hs, hs, e]; exact hg _
  · intro hg x
    have := hg (((b⁻¹ : GL n K) : Matrix n n K) *ᵥ x)
    rwa [hs, hs, e, mul_inv_mulVec] at this
end IsFrame
end GlobalTheory.OverCompare
