-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.integrable_Aloc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:46.221807+00:00
-- url     : https://prove2.me/submissions/600115df-8e77-41a1-a371-058c388c8e05

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution (h1 : Loc2) (hB : B0) (hA : A10) (hm : Mod N ω W μ₁ μ₂ φ₀) {S : Finset Pl}
    (c : HeckeCharacter ℚ) (x : ∀ v : S, Qv v.1) {s : ℂ} (hs : 0 < s.re) {κ : G2}
    (hκ : ∀ v, finAt v κ ∈ integralGL (Qv v) 2) (v : S) :
    Integrable (Aloc μ₁ μ₂ φ₀ c s S x κ v) (multHaar (Qv v.1)) := by
  obtain ⟨m, hmK⟩ := hB.2.2.2.2.2.1
  haveI := (hmK v.1).1
  haveI := (hmK v.1).2
  have hstd := (hB.1 v.1).1
  have hW : W2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) (φ₀ v.1) ∈ V2 (localAdelicChar ℚ v.1) (μ₁ v.1) (μ₂ v.1) :=
    Submodule.subset_span ⟨φ₀ v.1, hm.sb v.1, rfl⟩
  have hW' := (h1 (Qv v.1) (localAdelicChar ℚ v.1) hstd (μ₁ v.1) (μ₂ v.1) (hm.u₁ _) (hm.u₂ _)).1.stable _ hW (uni2 (x v))
  exact ((hA (Qv v.1) (localAdelicChar ℚ v.1) hstd (m v.1) (μ₁ v.1) (μ₂ v.1) (localChar c v.1) (hm.u₁ _) (hm.u₂ _)
    ((hB.1 v.1).2.2.2.2.2.2 c) _ hW _ hW').1 s hs).1 _ (hκ v.1)
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
