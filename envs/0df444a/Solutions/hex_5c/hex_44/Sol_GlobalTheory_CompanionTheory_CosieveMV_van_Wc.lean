-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveMV.van_Wc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:50:56.773838+00:00
-- url     : https://prove2.me/submissions/8a4e1c28-3ac4-4866-92ea-86afb635d964

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Theorems.hex_a1.hex_06.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_sup
import Theorems.hex_fe.hex_3d.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_congr
import Theorems.hex_59.hex_fe.Thm_GlobalTheory_CompanionTheory_CosieveMV_van_empty
import Theorems.hex_c8.hex_30.Thm_GlobalTheory_CompanionTheory_CosieveMV_cosieve_capS
import Theorems.hex_3c.hex_3b.Thm_GlobalTheory_CompanionTheory_CosieveMV_cosieve_Wc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveMV
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F}
namespace GlobalTheory.CompanionTheory.CosieveMV
theorem _root_.solution {ι : Type} [DecidableEq ι] {U : ι → ObjectProperty C} (hU : ∀ α, Cosieve (U α))
    (D : ℕ → ℕ → Prop) (E : ℕ → Prop) (hD : ∀ n j, D (n + 1) j → D n j ∧ E j ∧ ∀ i, j = i + 1 → D n i)
    (hcap : ∀ S : Finset ι, S.Nonempty → ∀ j, E j → Van F (capS U S) j) (A : Finset ι) :
    ∀ (S : Finset ι) (j : ℕ), D A.card j → Van F (Wc U A S) j := by
  induction A using Finset.induction_on with
  | empty =>
    intro S j _
    exact van_empty (fun T hT => by simpa using hT.1) j
  | insert a A ha ih =>
    intro S j hj
    rw [Finset.card_insert_of_notMem ha] at hj
    obtain ⟨d1, d2, d3⟩ := hD _ _ hj
    have key := van_sup (cosieve_Wc hU A S) (cosieve_capS hU (insert a S)) (ih S j d1)
      (hcap _ (Finset.insert_nonempty _ _) j d2) fun i hi => van_congr (fun T => ⟨fun h =>
        ⟨⟨h.1, fun α hα => h.2 α (Finset.mem_insert_of_mem hα)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩)
        (ih (insert a S) i (d3 i hi))
    refine van_congr (fun T => ⟨?_, ?_⟩) key
    · rintro (⟨⟨α, hα, hT⟩, hS⟩ | h)
      · exact ⟨⟨α, Finset.mem_insert_of_mem hα, hT⟩, hS⟩
      · exact ⟨⟨a, Finset.mem_insert_self _ _, h a (Finset.mem_insert_self _ _)⟩,
          fun α hα => h α (Finset.mem_insert_of_mem hα)⟩
    · rintro ⟨⟨α, hα, hT⟩, hS⟩
      rcases Finset.mem_insert.1 hα with rfl | h
      · refine Or.inr fun β hβ => ?_
        rcases Finset.mem_insert.1 hβ with rfl | h'
        · exact hT
        · exact hS β h'
      · exact Or.inl ⟨⟨α, h, hT⟩, hS⟩
end GlobalTheory.CompanionTheory.CosieveMV
