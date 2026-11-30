-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.exists_sub_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:30:55.499051+00:00
-- url     : https://prove2.me/submissions/9cf31739-b745-4a94-80a2-e202fd688d1f

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_69.hex_5a.Def_CompanionTheory_AutomorphicTheory_HarishChandraMultiplicity_HCMult
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_28.hex_d2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_GrowthOfBasic
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hK : KFSm) (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ)
    (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ) {v : smD ε σ} (hv : v ∈ KF ε σ) :
    ∃ S : Submodule ℂ (smD ε σ), FiniteDimensional ℂ S ∧ v ∈ S ∧ (S : Set (smD ε σ)) ⊆ KF ε σ ∧
      IsKStableSub ε (smE ε σ) S ∧ ∀ k ∈ Kset ε, ∀ w ∈ S, ∃ w' ∈ S, (w' : H) = σ k w := by
  obtain ⟨S, hSf, hvS, hSK⟩ := hv
  let S' : Submodule ℂ (smD ε σ) := S.comap (smD ε σ).subtype
  have hmap : S'.map (smD ε σ).subtype ≤ S := Submodule.map_comap_le _ _
  have hS'f : FiniteDimensional ℂ S' := by
    have e := Submodule.equivMapOfInjective (smD ε σ).subtype Subtype.val_injective S'
    have : FiniteDimensional ℂ (S'.map (smD ε σ).subtype) := Submodule.finiteDimensional_of_le hmap
    exact LinearEquiv.finiteDimensional e.symm
  have hKF : (S' : Set (smD ε σ)) ⊆ KF ε σ := fun w hw => ⟨S, hSf, hw, hSK⟩
  have hS'K : ∀ k ∈ Kset ε, ∀ w ∈ S', ∃ w' ∈ S', (w' : H) = σ k w := by
    intro k hk w hw
    have h1 : σ k w ∈ S := hSK k hk w hw
    have h2 : σ k w ∈ smD ε σ := (hK _ ε H σ hσ hirr).1 _ ⟨S, hSf, h1, hSK⟩
    exact ⟨⟨_, h2⟩, h1, rfl⟩
  exact ⟨S', hS'f, hvS, hKF, isKStableSub_of_kStable hσ (isDerivedOn_smE hσ) S' hS'f hS'K, hS'K⟩
end CompanionTheory.D.gk.HC
