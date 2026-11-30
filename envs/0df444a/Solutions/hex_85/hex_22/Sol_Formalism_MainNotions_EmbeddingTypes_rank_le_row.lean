-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.rank_le_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:06:34.803958+00:00
-- url     : https://prove2.me/submissions/54d943e0-e44b-41da-8f83-5779655cac33

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_41.hex_08.Thm_Formalism_MainNotions_EmbeddingTypes_rank_eq_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [Fintype (K →ₐ[Qp] LL)]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [FiniteDimensional LL V] [TopologicalSpace V] [IsModuleTopology LL V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul LL V] (ρ : Representation LL G V)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (hBK : BlochKatoDim PD LL) (hS : Splits LL (K := K) (Qp := Qp))
    (hc : ∀ x, Continuous fun g => ρ g x) (hcr : IsCrys PD ρ) (h0 : H0V ρ = ⊥)
    (hF : FilCount PD ρ) (m : ℕ)
    (hJ : ∀ τ : K →ₐ[Qp] LL, ∃ C L : Finset ℤ, (∀ a ∈ C, a < 0) ∧ L.card ≤ m ∧
      ∀ a, multV PD ρ τ a = if -a - 1 ∈ C ∪ L then 1 else 0) :
    finrank LL (FiniteCohomology PD ρ) ≤ finrank Qp K * m := by
  choose C Lo hC hLo hm using hJ
  have hmem : ∀ τ a, a ∈ (C τ ∪ Lo τ).image (fun b => -b - 1) ↔ -a - 1 ∈ C τ ∪ Lo τ := by
    intro τ a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      convert hb using 1
      show -(-b - 1) - 1 = b
      ring
    · intro h
      exact ⟨-a - 1, h, by show -(-a - 1) - 1 = a; ring⟩
  have hS1 : ∀ τ a, multV PD ρ τ a =
      if a ∈ (C τ ∪ Lo τ).image (fun b => -b - 1) then 1 else 0 := by
    intro τ a
    rw [hm τ a]
    by_cases h : -a - 1 ∈ C τ ∪ Lo τ
    · rw [if_pos h, if_pos ((hmem τ a).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hmem τ a).mp h'))]
  have h := rank_eq_count PD ρ hBK hS hc hcr h0 hF
    (fun τ => (C τ ∪ Lo τ).image (fun b => -b - 1)) hS1
  have hS' := hS
  obtain ⟨-, hcard⟩ := hS'
  have hb : ∀ τ, Formalism.RepresentationBoundsCohomology.negCount ((C τ ∪ Lo τ).image (fun b => -b - 1)).val ≤ m := by
    intro τ
    have hsub : ((C τ ∪ Lo τ).image (fun b => -b - 1)).filter (fun u => u < 0) ⊆
        (Lo τ).image (fun b => -b - 1) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨ha1, ha2⟩ := ha
      have h1 := (hmem τ a).mp ha1
      rw [Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · have := hC τ _ h1
        omega
      · exact Finset.mem_image.mpr ⟨-a - 1, h1, by show -(-a - 1) - 1 = a; ring⟩
    calc Multiset.card
          (Multiset.filter (fun u => u < 0) ((C τ ∪ Lo τ).image (fun b => -b - 1)).val)
        = (((C τ ∪ Lo τ).image (fun b => -b - 1)).filter (fun u => u < 0)).card := rfl
      _ ≤ ((Lo τ).image (fun b => -b - 1)).card := Finset.card_le_card hsub
      _ ≤ (Lo τ).card := Finset.card_image_le
      _ ≤ m := hLo τ
  rw [h, zero_add]
  calc _ ≤ ∑ _τ : K →ₐ[Qp] LL, m := Finset.sum_le_sum (fun τ _ => hb τ)
    _ = finrank Qp K * m := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
end Formalism.MainNotions.EmbeddingTypes
