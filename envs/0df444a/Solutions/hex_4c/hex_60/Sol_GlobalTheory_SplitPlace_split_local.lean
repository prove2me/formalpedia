-- Prove2me | solution 1 for GlobalTheory.SplitPlace.split_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:55.585588+00:00
-- url     : https://prove2.me/submissions/45df842b-7462-41e3-bb18-af881539ccf0

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_a7.hex_4e.Thm_GlobalTheory_SplitPlace_lift_dc
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_SplitPlace_lift_anti
import Theorems.hex_d4.hex_d9.Thm_GlobalTheory_SplitPlace_lift_reps
import Theorems.hex_e3.hex_1b.Thm_GlobalTheory_SplitPlace_exists_diag
import Theorems.hex_0c.hex_9e.Thm_GlobalTheory_SplitPlace_unif_facts
import Theorems.hex_b0.hex_d7.Thm_GlobalTheory_SplitPlace_suppAt_mul
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_50.hex_d6.Thm_GlobalTheory_SplitPlace_mem_GfC
import Theorems.hex_50.hex_84.Thm_GlobalTheory_SplitPlace_hecke_conj
import Theorems.hex_1e.hex_5f.Thm_GlobalTheory_SplitPlace_K_iff
import Theorems.hex_fd.hex_ed.Thm_GlobalTheory_SplitPlace_hecke_iff
import Theorems.hex_44.hex_05.Thm_GlobalTheory_SplitPlace_comp_bij
import Theorems.hex_81.hex_06.Thm_GlobalTheory_SplitPlace_isUnif
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_aa.hex_70.Thm_Formalism_UG_Final_CartanDecomp
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d5.hex_82.Thm_Formalism_UG_P_heckecomm_tr_dc
import Theorems.hex_e1.hex_ff.Thm_Formalism_UG_P_heckecomm_tr_mem
import Theorems.hex_64.hex_ea.Thm_Formalism_UG_P_heckecomm_tr_mul
import Theorems.hex_14.hex_05.Thm_Formalism_UG_P_heckecomm_tr_tr
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_LatDual_lamHat_selfDual_and_module
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_SplitCoord_exists_coord
import Theorems.hex_0b.hex_81.Thm_GlobalTheory_SplitLatBasis_exists_basis
import Theorems.hex_ac.hex_15.Thm_GlobalTheory_glint_doubleCoset_of_minuscule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
namespace GlobalTheory.SplitPlace
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (P : HeightOneSpectrum (𝓞 D.host.E)) (e : Formalism.L2.Theta.AE D), IsIdemAt e P → (∃ θ : GA D V → GA D V, (∀ g, SuppAt e V g → SuppAt e V (θ g)) ∧ (∀ x y, SuppAt e V x → SuppAt e V y → θ (x * y) = θ y * θ x) ∧ (∀ x, SuppAt e V x → θ (θ x) = x) ∧ (∀ k ∈ locPart V (KsphC V ∅) e, θ k ∈ KsphC V ∅) ∧ ∀ g, SuppAt e V g → ∃ a ∈ locPart V (KsphC V ∅) e, ∃ b ∈ locPart V (KsphC V ∅) e, θ g = a * g * b) ∧ (∀ g, SuppAt e V g → ∃ R : Finset (GA D V), (∀ γ ∈ R, SuppAt e V γ) ∧ IsCosetRep V (locPart V (KsphC V ∅) e) g R) ∧ ∀ ϖ : 𝓞 D.host.E, ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → (∀ k, k ≤ V.rank → ∃ α, IsHeckeElt V e (ϖ : D.host.E) k α) ∧ ∀ k α, IsHeckeElt V e (ϖ : D.host.E) k α → IsHeckeElt V (cA D e) (star (ϖ : D.host.E)) k α⁻¹ ∧ ∀ (ϖ' : 𝓞 D.host.E) α', ϖ' ∈ P.asIdeal → ϖ' ∉ P.asIdeal ^ 2 → IsHeckeElt V e (ϖ' : D.host.E) k α' → ∃ a ∈ locPart V (KsphC V ∅) e, ∃ b ∈ locPart V (KsphC V ∅) e, α' = a * α * b := by
  intro D V P e he
  obtain ⟨v, π, s, h1, h2, h3, h4, h5⟩ := GlobalTheory.SplitCoord.exists_coord e he.1
  obtain ⟨B, hB⟩ := GlobalTheory.SplitLatBasis.exists_basis V e v π s he.1.1 h2 h3 h4 (GlobalTheory.LatDual.lamHat_selfDual_and_module V).2
  obtain ⟨hex, hinj⟩ := comp_bij (V := V) (B := B) he.1 h1 h2
  have hK := fun g => K_iff (g := g) he.1 h2 h3 hB
  have hm : ∀ x y, SuppAt e V x → SuppAt e V y → SuppAt e V (x * y) := fun _ _ => suppAt_mul
  refine ⟨lift_anti hm hex hinj hK Formalism.UG.P.heckecomm_tr Formalism.UG.P.heckecomm_tr_mul Formalism.UG.P.heckecomm_tr_tr
    (Formalism.UG.P.heckecomm_tr_mem _) (Formalism.UG.P.heckecomm_tr_dc Formalism.UG.Final.CartanDecomp D.host.F v V.rank),
    fun g hg => ?_, fun ϖ hP hP2 => ?_⟩
  · obtain ⟨R, r1, r2, r3⟩ := lift_reps hm (fun _ => suppAt_inv) hex hinj hK
      (Formalism.UG.Final.GLintComm D.host.F v V.rank) hg
    exact ⟨R, r1, fun γ hγ => ⟨mem_GfC he.1 (r1 γ hγ), r2 γ hγ⟩, r3⟩
  · have hu := isUnif he h4 h5
    have hH := fun (ϖ : 𝓞 D.host.E) a b => hecke_iff he.1 h1 h2 h3 h4 hB (unif_facts (hu ϖ a b)).1
    refine ⟨fun k hk => ?_, fun k α hα => ⟨hecke_conj he.1.1 hα, fun ϖ' α' hP' hP2' hα' => ?_⟩⟩
    · obtain ⟨a, ha⟩ := exists_diag D.host.F v hk (unif_facts (hu ϖ hP hP2)).1 (unif_facts (hu ϖ hP hP2)).2
      obtain ⟨g, hg, rfl⟩ := hex a
      exact ⟨g, (hH ϖ hP hP2 k _).2 ⟨hg, ha⟩⟩
    · obtain ⟨s1, a1, a2, a3⟩ := (hH ϖ hP hP2 k _).1 hα
      obtain ⟨s2, b1, b2, b3⟩ := (hH ϖ' hP' hP2' k _).1 hα'
      exact lift_dc hm hex hinj hK s1 s2
        (GlobalTheory.glint_doubleCoset_of_minuscule D.host.F v V.rank k _ _ (hu ϖ hP hP2) (hu ϖ' hP' hP2') _ _ a1 a2 a3 b1 b2 b3)
end GlobalTheory.SplitPlace
