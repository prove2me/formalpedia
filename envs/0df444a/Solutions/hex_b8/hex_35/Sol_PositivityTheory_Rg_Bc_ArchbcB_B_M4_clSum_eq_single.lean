-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.clSum_eq_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:17.401597+00:00
-- url     : https://prove2.me/submissions/1f18e401-394c-4e54-8108-7aeaae4541e6

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Theorems.hex_26.hex_a4.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_rep_mk_eq
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (θ : G →* G) [TopologicalSpace G] (K : Subgroup G) (S : Set G) (wt f : G → ℂ) (δ0 : G)
    (hS0 : ∀ g : G, g⁻¹ * δ0 * θ g ∈ S)
    (hinv : ∀ g : G, wt (g⁻¹ * δ0 * θ g) * twOrb θ K (g⁻¹ * δ0 * θ g) f = wt δ0 * twOrb θ K δ0 f)
    (hone : ∀ c : TwCl θ, c.rep ∈ S → wt c.rep * twOrb θ K c.rep f ≠ 0 → ∃ g : G, c.rep = g⁻¹ * δ0 * θ g) :
    clSum θ K S wt f = wt δ0 * twOrb θ K δ0 f := by
  unfold clSum
  refine (finsum_eq_single _ (Quot.mk (fun x y : G => ∃ g, y = g⁻¹ * x * θ g) δ0 : TwCl θ) ?_).trans ?_
  · intro c hc
    by_contra hne
    split_ifs at hne with hcS
    · obtain ⟨g, hg⟩ := hone c hcS hne
      apply hc
      have e1 : Quot.mk (fun x y : G => ∃ g, y = g⁻¹ * x * θ g) (Quot.out c) = c := Quot.out_eq c
      rw [← e1]
      change Quot.mk _ (TwCl.rep c) = _
      rw [hg]
      exact (Quot.sound ⟨g, rfl⟩).symm
    · exact hne rfl
  · obtain ⟨g, hg⟩ := rep_mk_eq θ δ0
    rw [hg, if_pos (hS0 g), hinv g]
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
