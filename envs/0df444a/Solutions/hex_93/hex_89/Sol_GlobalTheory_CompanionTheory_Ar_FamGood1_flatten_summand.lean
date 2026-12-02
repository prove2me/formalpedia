-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.flatten_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:10:57.819419+00:00
-- url     : https://prove2.me/submissions/86f3896d-6561-4ed6-9dd8-3dc2ace0e4cf

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_fe.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_stable
import Theorems.hex_2e.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_map_span
import Theorems.hex_a1.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_locFree_of_bot
import Theorems.hex_63.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_fam_map
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a8.hex_87.Thm_PositivityTheory_Xgn_A_summand_of_quot_exists_dual
import Theorems.hex_13.hex_84.Thm_PositivityTheory_Xgn_summand_iff_locFree_quot
import Theorems.hex_a8.hex_74.Thm_PositivityTheory_Xgn_t_flatten_many


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω]
    [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (x : (Σ k, ι k) → Ω) (d : ℕ)
    (hm : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d)
    (hf : fnField O x = ⊤) (I : Type) [Fintype I] (E : Type) [AddCommGroup E] [Module Ω E]
    (U : I → Submodule Ω E) (Γ : I → (∀ k, ι k) → AddSubgroup E)
    (hΓ : ∀ j, IsLatFamily O x (Γ j) ∧ ∀ c, mseg x c ≠ 0 → ∃ S : Finset E,
      Γ j c = spanOver (chartRing O (mseg x) c) (S : Set E) ∧ Submodule.span Ω (S : Set E) = ⊤) :
    ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k))
      (z : (Σ k, ι' k) → Ω),
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧
      ∀ j c, mseg (joinCoord x z) c ≠ 0 →
        LocFree (chartRing O (mseg (joinCoord x z)) c) (Module.finrank Ω E)
          (spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ j (restrictChart c) : Set E)) ∧
        Summand (spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ j (restrictChart c) : Set E)) (U j) := by
  classical
  let W : Bool × I → Submodule Ω E := fun q => if q.1 then U q.2 else ⊥
  obtain ⟨K', i1, i2, ι', i3, z, hz, hfree⟩ := PositivityTheory.Xgn.t_flatten_many O Ω K ι x d hm hf (Bool × I)
    (fun q => Module.finrank Ω (E ⧸ W q)) (fun q => E ⧸ W q)
    (fun q c => (Γ q.2 c).map (W q).mkQ.toAddMonoidHom) (fun q => ⟨rfl, fam_map O x (hΓ q.2).1 _, by
      intro c hc
      obtain ⟨S, hS, hT⟩ := (hΓ q.2).2 c hc
      refine ⟨S.image (W q).mkQ, ?_, ?_⟩
      · rw [hS, map_span, Finset.coe_image]
      · rw [Finset.coe_image, ← Submodule.map_span, hT, Submodule.map_top, Submodule.range_mkQ]⟩)
  refine ⟨K', i1, i2, ι', i3, z, hz, fun j c hc => ?_⟩
  have key : ∀ q : Bool × I, LocFree (chartRing O (mseg (joinCoord x z)) c) (Module.finrank Ω (E ⧸ W q))
      ((spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ q.2 (restrictChart c) : Set E)).map
        (W q).mkQ.toAddMonoidHom) := by
    intro q
    rw [map_span]
    exact hfree q c hc
  have h0 := locFree_of_bot _ (span_stable _ _) (key (false, j))
  have h1 := h0
  rw [← (PositivityTheory.Xgn.A_summand_of_quot.exists_dual _ h0).1] at h1
  exact ⟨h1, (PositivityTheory.Xgn.summand_iff_locFree_quot _ (U j) _ _ _ h1).1 (key (true, j))⟩
end GlobalTheory.CompanionTheory.Ar.FamGood1
