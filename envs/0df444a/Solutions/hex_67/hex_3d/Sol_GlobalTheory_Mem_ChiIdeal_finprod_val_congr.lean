-- Prove2me | solution 1 for GlobalTheory.Mem.ChiIdeal.finprod_val_congr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:32:43.371529+00:00
-- url     : https://prove2.me/submissions/339fba04-261e-4ead-86bd-0b9088bf5589

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_34.hex_1f.Thm_GlobalTheory_Mem_ChiIdeal_finprod_val_eq_one
import Theorems.hex_9f.hex_31.Thm_GlobalTheory_Mem_ChiIdeal_finprod_val_add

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
variable {F : Type} [Field F] [NumberField F] [Algebra F L]
theorem solution (χ : HChar L) (hv : ∀ v, ∏ P ∈ aboveF (L := L) F v, χ.val P = 1)
    (n m : HeightOneSpectrum (𝓞 L) → ℤ) (hn : {w | n w ≠ 0}.Finite) (hm : {w | m w ≠ 0}.Finite)
    (h : ∀ w w', w'.under (𝓞 F) = w.under (𝓞 F) → n w' - m w' = n w - m w) :
    ∏ᶠ w, χ.val w ^ n w = ∏ᶠ w, χ.val w ^ m w := by
  have hd : {w | n w - m w ≠ 0}.Finite := (hn.union hm).subset fun w hw => by
    by_contra h0
    simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not] at h0
    exact hw (by rw [h0.1, h0.2, sub_self])
  have h1 := finprod_val_add χ _ m hd hm
  rw [finprod_val_eq_one χ hv _ hd h, one_mul] at h1
  simpa using h1
