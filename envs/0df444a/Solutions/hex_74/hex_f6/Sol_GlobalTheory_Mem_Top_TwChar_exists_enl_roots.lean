-- Prove2me | solution 1 for GlobalTheory.Mem.Top.TwChar.exists_enl_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:22.608693+00:00
-- url     : https://prove2.me/submissions/fc8a4380-ea5c-46cb-b5d4-829cc6984744

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Mem_BaseEnl_exists_enl
import Theorems.hex_6e.hex_9b.Thm_GlobalTheory_Mem_Top_TwFin_finite_pl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
variable {B B' : Base}
namespace GlobalTheory.Mem.Top.TwChar
theorem _root_.solution (T : TwDat B) (S : Finset ℂ) (hS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ B' : Base, Enl B B' ∧ (∀ z ∈ S, ∃ x : B'.LL, B'.embLL x = z) ∧
      ∀ (w : B.places.Pl) (z : ℂ), z ^ B.places.resChar w ^ T.k w = 1 → ∃ x : B'.LL, B'.embLL x = z := by
  classical
  have hpos : ∀ w, 0 < B.places.resChar w ^ T.k w := fun w => pow_pos (B.places.resChar_prime w).pos _
  obtain ⟨B', h, hS'⟩ := BaseEnl.exists_enl B (S ∪ (TwFin.finite_pl B T.pl).toFinset.biUnion fun w =>
    Polynomial.nthRootsFinset (B.places.resChar w ^ T.k w) (1 : ℂ)) (by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact hS z hz
      · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 hz
        rw [Polynomial.mem_nthRootsFinset (hpos w)] at hw
        exact IsAlgebraic.of_pow (hpos w) (hw ▸ isAlgebraic_one))
  refine ⟨B', h, fun z hz => hS' z (Finset.mem_union_left _ hz), fun w z hz => ?_⟩
  by_cases hw : B.places.resChar w ∈ T.pl
  · exact hS' z (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨w, (Set.Finite.mem_toFinset _).2 hw, (Polynomial.mem_nthRootsFinset (hpos w) _).2 hz⟩))
  · rw [(T.off w hw).2, pow_zero, pow_one] at hz
    exact ⟨1, by rw [map_one, hz]⟩
end GlobalTheory.Mem.Top.TwChar
