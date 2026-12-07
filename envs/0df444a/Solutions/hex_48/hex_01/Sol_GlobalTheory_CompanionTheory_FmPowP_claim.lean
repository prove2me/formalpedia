-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:21.277502+00:00
-- url     : https://prove2.me/submissions/465d1fec-9ef7-4601-bf00-d12202bc5a02

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_a2.hex_24.Thm_GlobalTheory_CompanionTheory_FmPowP_sel_empty
import Theorems.hex_a6.hex_c5.Thm_GlobalTheory_CompanionTheory_FmPowP_one_ofLev
import Theorems.hex_28.hex_d4.Thm_GlobalTheory_CompanionTheory_FmPowP_one_comm
import Theorems.hex_5e.hex_0a.Thm_GlobalTheory_CompanionTheory_FmPowP_step
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] {S : Set (Pl E)} {P : Finset (Pl E)} {B : Block E}
  {e : B.κ ≃ ∀ w : P, κ w} {U₁ U₂ : ∀ w : Pl E, Subgroup (GLw B.a w × GLw B.b w)} {L : LM κ B.a B.b}
variable (hAlg : FmAlg) (hAt : FmAtP) (hCM : Tail.ConvMul) (hAct : ActAlg) (hId : ActIdem) (hS : IsSection S)
  (hP : (↑P : Set (Pl E)) ⊆ S) (hU₁ : IsLev U₁) (hU₂ : IsLev U₂) (hok : L.Ok P) (hs : ∀ w, L.s w = idem (U₁ w))
  (ht : ∀ w, L.t w = idem (U₂ w))
  (hinv : ∀ w ∈ P, ∀ x y, ∀ u ∈ U₁ w, ∀ g, L.m w x y (u * g) = L.m w x y g ∧ L.m w x y (g * u) = L.m w x y g)
include hAlg hAt hCM hAct hId hS hP hU₁ hU₂ hok hs ht hinv
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution (v₀ : P) (Q : Finset (Pl E)) (hQ : Q ⊆ P) :
    (∀ G : Unit × B.κ → H E B.a B.b → ℂ, (∀ i, OfLev S U₁ U₂ (G i)) →
      ∀ i, OfLev S U₁ U₂ (convF B.ν (fm S P B e (sel U₁ L Q)) G i)) ∧
    ∀ v : P, v.1 ∉ Q → ∀ G : Unit × B.κ → H E B.a B.b → ℂ, (∀ i, OfLev S U₁ U₂ (G i)) →
      convF B.ν (fm S P B e (sel U₁ L Q)) (convF B.ν (fm S P B e (sel U₁ L {v.1})) G) =
        convF B.ν (fm S P B e (sel U₁ L {v.1})) (convF B.ν (fm S P B e (sel U₁ L Q)) G) := by
  have hO := fun (t : P) G hG => one_ofLev (e := e) hAt hAct hId hS hP hU₁ hU₂ hok hs ht hinv t G hG
  have hE := fun G hG => sel_empty (e := e) hAt hId hS hP hU₁ hU₂ hok hs ht v₀ G hG
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨fun G hG => by rw [hE G hG]; exact hG, fun v _ G hG => ?_⟩
    rw [hE G hG, hE _ (hO v G hG)]
  | insert u Q hu ih =>
    have huP : u ∈ P := hQ (Finset.mem_insert_self _ _)
    have hQP : Q ⊆ P := fun x hx => hQ (Finset.mem_insert_of_mem hx)
    obtain ⟨c₁, c₂⟩ := ih hQP
    have hst : ∀ G : Unit × B.κ → H E B.a B.b → ℂ, (∀ i, OfLev S U₁ U₂ (G i)) →
        convF B.ν (fm S P B e (sel U₁ L (insert u Q))) G =
          convF B.ν (fm S P B e (sel U₁ L {u})) (convF B.ν (fm S P B e (sel U₁ L Q)) G) := by
      intro G hG
      rw [Finset.insert_eq]
      exact step hAlg hCM hS hP hU₁ hU₂ hok hs ht hinv (Finset.singleton_subset_iff.2 huP) hQP
        (Finset.disjoint_singleton_left.2 hu) G hG
    refine ⟨fun G hG => ?_, fun v hv G hG => ?_⟩
    · rw [hst G hG]
      exact hO ⟨u, huP⟩ _ (c₁ G hG)
    · have hvu : v.1 ≠ u := fun h => hv (h ▸ Finset.mem_insert_self _ _)
      have hvQ : v.1 ∉ Q := fun h => hv (Finset.mem_insert_of_mem h)
      rw [hst _ (hO v G hG), hst G hG, c₂ v hvQ G hG]
      exact one_comm hAt hAct hId hS hP hU₁ hU₂ hok hs ht hinv ⟨u, huP⟩ v
        (fun h => hvu (congrArg Subtype.val h).symm) _ (c₁ G hG)
end GlobalTheory.CompanionTheory.FmPowP
