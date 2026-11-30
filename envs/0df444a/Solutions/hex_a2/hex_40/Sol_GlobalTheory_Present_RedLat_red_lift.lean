-- Prove2me | solution 1 for GlobalTheory.Present.RedLat.red_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:29:44.25014+00:00
-- url     : https://prove2.me/submissions/1be864a0-047c-4d80-bac8-acee354e8385

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_84.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLattice
import Theorems.hex_5c.hex_4c.Thm_GlobalTheory_Present_RedLat_sum_del
import Theorems.hex_b1.hex_d3.Thm_GlobalTheory_Present_RedLat_card_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Present GlobalTheory.Present.RedLat
open scoped LaurentSeries PowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.Present.RedLat
theorem _root_.solution {l : ℕ} [Fact l.Prime] [CharP k l] {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩}
    (hι : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι) (hs : Function.Surjective (algebraMap O k))
    (e : {δ // δ ∈ W.DelF} ≃ {z : ℤ_[l] // z ^ (l - 1) = 1})
    (he : ∀ δ a, PowerSeries.map (algebraMap O k) (W.γ₀ δ.1 a) =
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.deltaPi k l (e δ).1 (PowerSeries.map (algebraMap O k) a)) :
    (∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩)) ∧
    (∀ c : k⟦X⟧, ∃ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) ∧
      ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩)) := by
  constructor
  · intro a ha
    refine (hι.2.2.1 _).1 fun z hz => ?_
    have := he (e.symm ⟨z, hz⟩) a
    rw [Equiv.apply_symm_apply, ha _ (e.symm ⟨z, hz⟩).2] at this
    exact this.symm
  · intro c
    obtain ⟨b, hb⟩ := hι.2.1 c
    have hinv := (hι.2.2.1 b).2 ⟨c, hb⟩
    obtain ⟨b₀, rfl⟩ := PowerSeries.map_surjective (algebraMap O k) hs b
    obtain ⟨d, hd⟩ := hs ((W.DelF.card : ℕ) : k)⁻¹
    refine ⟨∑ δ ∈ W.DelF, W.γ₀ δ (d • b₀), ?_, ?_⟩
    · intro g hg
      rw [map_sum, ← sum_del W (fun δ => W.γ₀ δ (d • b₀)) hg]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [map_mul]
      rfl
    · rw [hb, map_sum]
      congr 1
      have h1 : ∀ δ ∈ W.DelF, PowerSeries.map (algebraMap O k) (W.γ₀ δ (d • b₀)) =
          ((W.DelF.card : ℕ) : k)⁻¹ • PowerSeries.map (algebraMap O k) b₀ := by
        intro δ hδ
        rw [map_smul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, hd, he ⟨δ, hδ⟩,
          hinv _ (e ⟨δ, hδ⟩).2, PowerSeries.smul_eq_C_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        mul_inv_cancel₀ (card_ne_zero W e), one_smul]
end GlobalTheory.Present.RedLat
