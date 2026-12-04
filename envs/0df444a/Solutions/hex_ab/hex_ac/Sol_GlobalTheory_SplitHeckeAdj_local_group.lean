-- Prove2me | solution 1 for GlobalTheory.SplitHeckeAdj.local_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:01:40.820435+00:00
-- url     : https://prove2.me/submissions/fcbe62b1-6d57-4418-bd26-46211fa550df

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_20.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresDoubleCosetAdjointCommuteStatement
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_SplitHeckeAdj_fin_inj
import Theorems.hex_5f.hex_e2.Thm_GlobalTheory_SplitHeckeAdj_fin_lift
import Theorems.hex_50.hex_26.Thm_GlobalTheory_SplitHeckeAdj_mem_J
import Theorems.hex_68.hex_48.Thm_GlobalTheory_SplitHeckeAdj_chi_eq
import Theorems.hex_ac.hex_ca.Thm_GlobalTheory_SplitHeckeAdj_supp_fin
import Theorems.hex_5b.hex_f0.Thm_GlobalTheory_SplitHeckeAdj_commute_compl
import Theorems.hex_05.hex_b2.Thm_GlobalTheory_SplitHeckeAdj_transport_local
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f7.hex_41.Thm_GlobalTheory_LevSplit_supp_fin
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti
import Theorems.hex_29.hex_22.Thm_GlobalTheory_T_level_hyperspecial_trivialCharacter_splits_off_places
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHeckeAdj
variable {D : D7}
variable (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
  (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1)
include hβ
namespace GlobalTheory.SplitHeckeAdj
theorem _root_.solution (P : Formalism.L2.DIV.Pl D.host.E) (e : Formalism.L2.Theta.AE D) (he : IsIdemAt e P)
    (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ IsConjPl PP P) :
    ∃ Lc : Subgroup (Bridge.Gf V), (∀ g, SuppAt e V g → fin V g ∈ Lc) ∧
      (∀ k ∈ (levEnv V β L).J, ∃ k₁ ∈ (levEnv V β L).J, ∃ k₂ ∈ (levEnv V β L).J,
        k₁ ∈ Lc ∧ k = k₁ * k₂ ∧ ∀ l ∈ Lc, Commute k₂ l) ∧
      (∀ k : (levEnv V β L).J, (k : Bridge.Gf V) ∈ Lc → (levEnv V β L).χ k = 1) ∧
      (∃ θ : Bridge.Gf V → Bridge.Gf V, (∀ g ∈ Lc, θ g ∈ Lc) ∧ (∀ x ∈ Lc, ∀ y ∈ Lc, θ (x * y) = θ y * θ x) ∧
        (∀ x ∈ Lc, θ (θ x) = x) ∧ (∀ k ∈ (levEnv V β L).J ⊓ Lc, θ k ∈ (levEnv V β L).J) ∧
        ∀ g ∈ Lc, ∃ a ∈ (levEnv V β L).J ⊓ Lc, ∃ b ∈ (levEnv V β L).J ⊓ Lc, θ g = a * g * b) ∧
      ∀ k ∈ locPart V (KsphC V ∅) e, fin V k ∈ (levEnv V β L).J := by
  have hP : IsPrimeIdem P e (e + cA D e) := Or.inl ⟨he, rfl⟩
  have h01 := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P e _ hP
  have hff := h01.1
  have hcf := h01.2.1
  have h02 := ((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).1 _ hff hcf).1
  refine h02.elim fun L₀ hL₀ => ?_
  have h1 : ((1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top
  have h03 := (GlobalTheory.T.level_hyperspecial_trivialCharacter_splits_off_places V β Λ 1 (flag1L L) hβ).2 P e _ hP h1 hoff
  have hK := h03.1
  have hχ := h03.2.1
  have hsp := h03.2.2
  have hL : ∀ g, g ∈ L₀ ↔ SuppAt e V g := hL₀
  have hKJ : ∀ k ∈ locPart V (KsphC V ∅) e, fin V k ∈ (levEnv V β L).J := fun k hk =>
    (mem_J V β L (supp_fin V he hk.2)).2 ((hK k hk.2).2 hk.1)
  have h04 := (GlobalTheory.T.involution_spherical_hecke_anti V P e he).1
  have h05 := transport_local (fin V) (GfC V) (levG V β (flag1L L)) L₀ (levEnv V β L).J (SuppAt e V)
    (SuppF V (1 - (e + cA D e))) (KsphC V ∅) (fun k => ((levEnv V β L).χ k : ℂ)) (levChi V β (flag1L L))
    (fin_lift V) (fun g g' => fin_inj V) (fun g => mem_J V β L) (fun g hg => hg.1) hL (fun g => supp_fin V he)
    (fun g g' => commute_compl V _ hff hcf) (fun g => chi_eq V β L) hK hχ hsp h04
  exact ⟨L₀.map (fin V), fun g hg => ⟨g, (hL g).2 hg, rfl⟩, h05.1, fun k hk => Units.ext (h05.2.1 k hk), h05.2.2, hKJ⟩
end GlobalTheory.SplitHeckeAdj
