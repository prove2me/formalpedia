-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.exists_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:31.714636+00:00
-- url     : https://prove2.me/submissions/16e1efc0-fbda-4e7d-9b3d-a4d926146d83

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_33.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_genMap_germ
import Theorems.hex_d9.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_res
import Theorems.hex_34.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution (hgen : IsCptGen ξ) (V : X.Opens) (hV : genPt ξ ∈ V)
    (hcl : ∀ q ∈ V, genPt ξ ⤳ q) (a : Ω) (ha : ∀ p : Cpt ξ, p.1 ∈ V → a ∈ regAt ξ p) :
    ∃ f, val ξ V hV f = a := by
  have key : ∀ q : V, ∃ (O : X.Opens) (_ : q.1 ∈ O) (hle : O ≤ V) (hξ : genPt ξ ∈ O) (f : Γ(X, O)),
      val ξ O hξ f = a := by
    rintro ⟨q, hq⟩
    obtain ⟨g, hg⟩ := ha ⟨q, hcl q hq⟩ hq
    obtain ⟨O, hqO, f, hf⟩ := TopCat.Presheaf.germ_exist X.presheaf g
    have hξ : genPt ξ ∈ O ⊓ V := (hcl q hq).mem_open (O ⊓ V).2 ⟨hqO, hq⟩
    refine ⟨O ⊓ V, ⟨hqO, hq⟩, inf_le_right, hξ, X.presheaf.map (homOfLE inf_le_left).op f, ?_⟩
    rw [val_res, ← genMap_germ ξ O _ ⟨q, hcl q hq⟩ hqO, hf]
    exact hg
  choose O hqO hle hξ f hf using key
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' O V (fun i => homOfLE (hle i))
    (fun q hq => Opens.mem_iSup.2 ⟨⟨q, hq⟩, hqO ⟨q, hq⟩⟩) f (by
      intro i j
      by_cases hne : genPt ξ ∈ O i ⊓ O j
      · apply val_injective hgen (O i ⊓ O j) hne (fun q hq => hcl q (hle i hq.1))
        have e1 := val_res ξ (inf_le_left : O i ⊓ O j ≤ O i) hne (f i)
        have e2 := val_res ξ (inf_le_right : O i ⊓ O j ≤ O j) hne (f j)
        exact e1.trans ((hf i).trans ((hf j).symm.trans e2.symm))
      · exfalso
        apply hne
        exact ⟨hξ i, hξ j⟩)
  refine ⟨s, ?_⟩
  have := val_res ξ (hle ⟨_, hV⟩) (hξ ⟨_, hV⟩) s
  rw [← this]
  have h2 := hs ⟨_, hV⟩
  exact (congrArg _ h2).trans (hf ⟨_, hV⟩)
end GlobalTheory.CompanionTheory.Ar.AddBlock
