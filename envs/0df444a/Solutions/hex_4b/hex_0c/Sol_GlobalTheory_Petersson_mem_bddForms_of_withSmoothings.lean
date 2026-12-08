-- Prove2me | solution 1 for GlobalTheory.Petersson.mem_bddForms_of_withSmoothings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:35.424813+00:00
-- url     : https://prove2.me/submissions/df07277c-1984-41a7-a24b-5c0a0e960758

import Mathlib
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Theorems.hex_5c.hex_eb.Thm_GlobalTheory_Petersson_mem_bddForms_of_cuspSub
import Theorems.hex_d6.hex_80.Thm_GlobalTheory_Petersson_smoothing_mem_bddForms
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Petersson
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} {φ ψ F : GA E a → ℂ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]
open GlobalTheory.CuspQuot GlobalTheory.AutGrowth
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] {α β : Lie E a → ℂ}
namespace GlobalTheory.Petersson
theorem _root_.solution (hB : GlobalTheory.Published.CuspFormsBoundedGL) (hω : ω.IsUnitary) {π : CuspSub E a}
    (h : π.HasCentChar ω) {φ : Sm E a} (hφ : φ ∈ withSmoothings π) : φ.1 ∈ bddForms E a ω := by
  refine (sup_le (fun ψ hψ => mem_bddForms_of_cuspSub hB hω h hψ) (Submodule.span_le.2 ?_) :
    withSmoothings π ≤ (bddForms E a ω).comap (Sm E a).subtype) hφ
  rintro F ⟨f, ψ, hf, hψ, e⟩
  change F.1 ∈ bddForms E a ω
  rw [e]
  exact smoothing_mem_bddForms volume hf (mem_bddForms_of_cuspSub hB hω h hψ)
end GlobalTheory.Petersson
