-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:52.534775+00:00
-- url     : https://prove2.me/submissions/5dd161fd-5984-4111-993f-64d44da63105

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_3b.hex_6d.Thm_GlobalTheory_CompanionTheory_LocGrStep_pack
import Theorems.hex_cc.hex_5c.Thm_GlobalTheory_CompanionTheory_LocGrStep_index_zero_extend_bijective
import Theorems.hex_76.hex_c9.Thm_GlobalTheory_CompanionTheory_LocGrStep_split_bij
import Theorems.hex_52.hex_3d.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_split
import Theorems.hex_09.hex_d5.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_zero
import Theorems.hex_d7.hex_9f.Thm_GlobalTheory_CompanionTheory_LocGrStep_van_step
import Theorems.hex_30.hex_16.Thm_GlobalTheory_CompanionTheory_LocGrStep_exA
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_CompanionTheory_LocGrStep_unA
import Theorems.hex_85.hex_ae.Thm_GlobalTheory_CompanionTheory_LocGrStep_ex_step
import Theorems.hex_da.hex_64.Thm_GlobalTheory_CompanionTheory_LocGrStep_un_step
import Theorems.hex_88.hex_09.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_eq
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T)
    (hc : E.GrConst Fil) (r : ℤ) (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r')
    (h0 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can r j) (h1 : ∀ j, LG (Fl Fil E) (Cut.E1 E) Cut.can (r - 1) j) (j : ℕ) :
    LG Fil E σ r j := by
  obtain ⟨π, ε, θ, P⟩ := pack Q hF E σ hc r hQ
  refine ⟨van_step hF P h0 h1 j, fun q hq => ?_⟩
  cases j with
  | zero =>
    refine ⟨fun c => ?_, fun x hx h I => ?_⟩
    · obtain ⟨x, b, hx, hb, hz⟩ := exA hF hc P h0 hq c
      have e : c = b := sub_eq_zero.1 (P.inj0 (hz.trans (map_zero _).symm))
      let e0 : Idx 0 d ≃ Idx 0 (d + 1) := Equiv.ofBijective _ index_zero_extend_bijective
      refine ⟨fun J => x (e0.symm J), fun I => hx _, ?_⟩
      rw [e]
      refine rep_eq hb fun s => ?_
      rw [sum_zero]
      refine Finset.sum_congr rfl fun I _ => ?_
      have e1 : e0.symm (ia I) = I := e0.symm_apply_apply I
      change _ = E.form σ (Fin.succ ∘ I.1) (x (e0.symm (ia I))) s
      rw [e1]
    · obtain ⟨I, rfl⟩ := index_zero_extend_bijective.2 I
      exact (unA hF hc P h0 hq (fun I => x (ia I)) (fun I => hx _) 0
        (rep_eq h fun s => sum_zero _) (map_zero _)).1 I
  | succ k =>
    have hr : r = k + 1 + q := by rw [hq]; push_cast; ring
    refine ⟨fun c => ?_, fun x hx h J => ?_⟩
    · obtain ⟨xa, xb, hxa, hxb, hrep⟩ := ex_step hF hc P h0 h1 hr c
      let e0 : Idx (k + 1) d ⊕ Idx k d ≃ Idx (k + 1) (d + 1) := Equiv.ofBijective _ split_bij
      refine ⟨fun J => Sum.elim xa xb (e0.symm J), fun J => ?_, rep_eq hrep fun s => ?_⟩
      · change Sum.elim xa xb (e0.symm J) ∈ _
        rcases e0.symm J with I | I
        · exact hxa I
        · exact hxb I
      · rw [sum_split]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun I _ => ?_) (Finset.sum_congr rfl fun I _ => ?_)
        · have e1 : e0.symm (ia I) = Sum.inl I := e0.symm_apply_apply (Sum.inl I)
          change _ = E.form σ (Fin.succ ∘ I.1) (Sum.elim xa xb (e0.symm (ia I))) s
          rw [e1]
          rfl
        · have e1 : e0.symm (ib I) = Sum.inr I := e0.symm_apply_apply (Sum.inr I)
          change _ = E.form σ (Fin.cons 0 (Fin.succ ∘ I.1)) (Sum.elim xa xb (e0.symm (ib I))) s
          rw [e1]
          rfl
    · obtain ⟨ha, hb⟩ := un_step hF hc P h0 h1 hr (fun I => x (ia I)) (fun I => x (ib I)) (fun I => hx _) (fun I => hx _)
        (rep_eq h fun s => sum_split _)
      obtain ⟨I | I, rfl⟩ := split_bij.2 J
      · exact ha I
      · exact hb I
end GlobalTheory.CompanionTheory.LocGrStep
