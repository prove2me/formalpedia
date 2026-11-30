-- Prove2me | solution 1 for PositivityTheory.EqVol.master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:12.520646+00:00
-- url     : https://prove2.me/submissions/c50018ac-0afa-4c9c-aaa8-b99cbc21467e

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Theorems.hex_6d.hex_70.Thm_PositivityTheory_EqVol_unimod
import Theorems.hex_d9.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_relIndex_inf_eq_of_mem_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]
namespace PositivityTheory.EqVol
theorem _root_.solution : ∀ (G : Type) [Group G] (S Γ : Subgroup G) (𝒦 : Set (Subgroup G)), (∀ K ∈ 𝒦, K ≤ S) → (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ⊓ K' ∈ 𝒦) → (∀ K ∈ 𝒦, ∀ g : G, K.map (MulAut.conj g).toMonoidHom ∈ 𝒦) → (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K.relIndex K' ≠ 0) → (∀ K ∈ 𝒦, ∀ s ∈ S, ∃ γ ∈ Γ, ∃ k ∈ K, s = γ * k) → Γ ≤ Subgroup.closure {x : G | ∀ n : ℕ, 0 < n → ∃ y : G, y ^ n = x} → (∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ z ∈ Subgroup.center G, ∃ s ∈ S, g ^ n = z * s) → ∀ K ∈ 𝒦, ∀ g : G, (K ⊓ Γ).relIndex (K.map (MulAut.conj g).toMonoidHom ⊓ Γ) = (K.map (MulAut.conj g).toMonoidHom ⊓ Γ).relIndex (K ⊓ Γ) ∧ (K ⊓ Γ).relIndex (K.map (MulAut.conj g).toMonoidHom ⊓ Γ) ≠ 0 := by
  intro G _ S Γ 𝒦 h1 h2 h3 h4 h5 h6 h7 K hK g
  have hK' := h3 K hK g
  have e := unimod S Γ K (fun g => ⟨h4 _ hK _ (h3 K hK g), h4 _ (h3 K hK g) _ hK⟩) (h5 K hK) h6 h7 g
  have a := GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_inf_eq_of_mem_mul G Γ K _ fun k hk => h5 _ (h2 _ hK _ hK') k (h1 _ hK' hk)
  have b := GlobalTheory.CompanionTheory.Ar.Cmp.relIndex_inf_eq_of_mem_mul G Γ _ K fun k hk => h5 _ (h2 _ hK' _ hK) k (h1 _ hK hk)
  rw [a, b]
  exact ⟨e, h4 _ hK _ hK'⟩
end PositivityTheory.EqVol
