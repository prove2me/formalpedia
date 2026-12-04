-- Prove2me | solution 1 for GlobalTheory.Mem.ChiIdeal.ordSub_conj_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:27:29.229481+00:00
-- url     : https://prove2.me/submissions/3f1ffb4c-1523-45f1-869b-49294c5b74ef

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_Mem_ChiIdeal_frac_of_mul_eq_one
import Theorems.hex_88.hex_2b.Thm_GlobalTheory_Mem_ChiIdeal_ordSub_mul
import Theorems.hex_f3.hex_8e.Thm_GlobalTheory_Mem_ChiIdeal_ordSub_one
import Theorems.hex_43.hex_25.Thm_GlobalTheory_Mem_ChiIdeal_ordSub_conj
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
theorem solution {c : L ≃+* L} {w w' : HeightOneSpectrum (𝓞 L)} (h : ConjPl c w w')
    {A B : Submodule (𝓞 L) L} (hB : ∀ x, x ∈ B ↔ c x ∈ A) (h1 : A * B = 1) : ordSub w' A = -ordSub w A := by
  obtain ⟨fA, a, ha⟩ := frac_of_mul_eq_one h1
  obtain ⟨fB, b, hb⟩ := frac_of_mul_eq_one ((mul_comm B A).trans h1)
  have h2 := ordSub_mul fA a ha fB b hb w
  rw [h1, ordSub_one, ← ordSub_conj h hB] at h2
  omega
