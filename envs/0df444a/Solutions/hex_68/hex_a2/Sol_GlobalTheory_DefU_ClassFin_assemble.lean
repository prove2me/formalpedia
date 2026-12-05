-- Prove2me | solution 1 for GlobalTheory.DefU.ClassFin.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:07.704579+00:00
-- url     : https://prove2.me/submissions/574542cf-bb91-4a29-981a-eb7a9fedc0ee

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.ClassFin
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
namespace GlobalTheory.DefU.ClassFin
theorem _root_.solution {g γ f₁ s k x₀ x₁ : UA E n} (hx₀ : x₀ ∈ infU E n) (hx₁ : x₁ ∈ infU E n) (hs : s ∈ finU E n)
    (h1 : g = x₀ * (f₁ * s * k)) (h2 : γ = x₁ * f₁) :
    ∃ x ∈ infU E n, g = γ * s * x * k := by
  have hy : γ⁻¹ * (x₀ * x₁⁻¹) * γ ∈ infU E n := by
    have := Subgroup.Normal.conj_mem' (inferInstance : (infU E n).Normal) (x₀ * x₁⁻¹) (mul_mem hx₀ (inv_mem hx₁)) γ
    exact this
  refine ⟨_, hy, ?_⟩
  rw [mul_assoc γ s, fin_mul_inf hs hy]
  subst h2 h1
  group
end GlobalTheory.DefU.ClassFin
