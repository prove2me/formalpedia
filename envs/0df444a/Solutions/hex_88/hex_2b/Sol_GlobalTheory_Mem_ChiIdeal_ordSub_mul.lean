-- Prove2me | solution 1 for GlobalTheory.Mem.ChiIdeal.ordSub_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:49:57.98543+00:00
-- url     : https://prove2.me/submissions/5262cbeb-78fe-4601-b447-33e92719a70c

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_Mem_ChiIdeal_ordF_le_iff
import Theorems.hex_12.hex_be.Thm_GlobalTheory_Mem_ChiIdeal_exists_gen
import Theorems.hex_92.hex_c6.Thm_P2M_GlobalTheory_Mem_Chr_DetOrd_ordF_mul__6abcfac2e6ab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiIdeal
open GlobalTheory.Mem.Chr.DetOrd
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.ChiIdeal
theorem _root_.solution {A B : Submodule (𝓞 L) L} (hA : IsFractional (𝓞 L)⁰ A) (a0 : Lˣ) (ha0 : (a0 : L) ∈ A)
    (hB : IsFractional (𝓞 L)⁰ B) (b0 : Lˣ) (hb0 : (b0 : L) ∈ B) (w : HeightOneSpectrum (𝓞 L)) :
    ordSub w (A * B) = ordSub w A + ordSub w B := by
  obtain ⟨a, ha, ea, hla⟩ := exists_gen hA a0 ha0 w
  obtain ⟨b, hb, eb, hlb⟩ := exists_gen hB b0 hb0 w
  rw [← ea, ← eb, ← ordF_mul']
  refine IsLeast.csInf_eq ⟨⟨a * b, Submodule.mul_mem_mul ha hb, rfl⟩, ?_⟩
  rintro n ⟨k, hk, rfl⟩
  rw [ordF_le_iff]
  refine Submodule.mul_induction_on (C := fun x => w.valuation L x ≤ w.valuation L ((a * b : Lˣ) : L)) hk
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [Units.val_mul, map_mul, map_mul]
    exact mul_le_mul' (hla x hx) (hlb y hy)
  · exact Valuation.map_add_le _ hx hy
end GlobalTheory.Mem.ChiIdeal
