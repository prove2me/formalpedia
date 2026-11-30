-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.psiMod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:34.011284+00:00
-- url     : https://prove2.me/submissions/1c05094b-e3c2-41c8-8fb8-b5b868ef160c

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_0d.hex_68.Thm_GlobalTheory_PsiLemmaCompare_image_sh_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution {l : ℕ} (R : RingPG k l) (ψ : k⸨X⸩ →ₗ[k] k⸨X⸩) (hψ : FrobeniusBinomialReduction.PsiRing R ψ)
    (f g₀ g Ψ : V →ₗ[k] V) :
    OnePlusPowerCharacters.PsiMod l ψ f g₀ g Ψ ↔
      (∀ a x, Ψ (a • f x) = ψ a • x) ∧ (∀ x, Ψ (g x) = g₀ (Ψ x)) ∧
        ∀ M₀ : Submodule k⟦X⟧ V, IsLat M₀ → CondC g₀ M₀ → FrobeniusBinomialReduction.PsiShift l g Ψ (pull f M₀) :=
  ⟨fun h => ⟨h.1, h.2.1, fun M₀ hM hc => (h.2.2 M₀ hM).2 hc⟩,
   fun h => ⟨h.1, h.2.1, fun M₀ hM =>
    ⟨fun a h1 h2 => image_sh_pull ψ f Ψ a (hψ.2.2.2 a h1 h2) h.1 M₀, h.2.2 M₀ hM⟩⟩⟩
end GlobalTheory.PsiLemmaCompare
