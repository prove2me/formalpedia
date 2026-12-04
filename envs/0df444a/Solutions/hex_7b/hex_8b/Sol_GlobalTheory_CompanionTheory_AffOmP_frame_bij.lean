-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.frame_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:13:11.146871+00:00
-- url     : https://prove2.me/submissions/2cd379f9-28a5-4eff-99ac-0a48c726b075

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_unique
import Theorems.hex_b1.hex_31.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_sum
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_fc.hex_85.Thm_GlobalTheory_CompanionTheory_LocGrStep_loc_gr
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_sum
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution (Q : Poly Φ) (hF : IsFil Φ Fil) (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) (a : ℕ)
    (hQ : ∀ r' ≤ (a : ℤ) + 1, Q.Crit Fil r') (hbot : (Fil 1).S E.D = ⊥)
    (Cl : (Fin a → Fin d) → Φ.A.obj E.D →ₗ[R] CH.H (gr Fil (a : ℤ)) a)
    (hCl : ∀ I x, Rep (Fil (a : ℤ)) (Fil ((a : ℤ) + 1)) (E.form σ I x) (Cl I x)) :
    Function.Bijective fun x : Idx a d → Φ.A.obj E.D => ∑ J : Idx a d, Cl J.1 (x J) := by
  obtain ⟨-, hL⟩ := GlobalTheory.CompanionTheory.LocGrStep.loc_gr Q hF E σ hc (a : ℤ) hQ a
  obtain ⟨h2, h3⟩ := hL 0 (by simp)
  have hx0 : ∀ x : Φ.A.obj E.D, x ∈ (Fil ((0 : ℕ) : ℤ)).S E.D := fun x => by
    rw [hF.top _ (by simp)]
    trivial
  have hrep : ∀ x : Idx a d → Φ.A.obj E.D, Rep (Fil (a : ℤ)) (Fil ((a : ℤ) + 1))
      (fun s => ∑ J : Idx a d, E.form σ J.1 (x J) s) (∑ J : Idx a d, Cl J.1 (x J)) := fun x =>
    rep_sum Finset.univ (fun J : Idx a d => E.form σ J.1 (x J)) _ (fun J _ => hCl J.1 (x J)) ⟨0, map_zero _, rfl, fun s => rfl⟩
  have hinj : ∀ x : Idx a d → Φ.A.obj E.D, ∑ J : Idx a d, Cl J.1 (x J) = 0 → x = 0 := by
    intro x hx
    have h4 := h3 x (fun J => hx0 _) (by
      have := hrep x
      rw [hx] at this
      exact this)
    funext J
    have h5 := h4 J
    have e : (Fil (((0 : ℕ) : ℤ) + 1)).S E.D = ⊥ := by simpa using hbot
    rw [e] at h5
    exact Ideal.mem_bot.1 h5
  refine ⟨fun x y hxy => ?_, fun c => ?_⟩
  · have := hinj (x - y) (by
      simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hxy)
    exact sub_eq_zero.1 this
  · obtain ⟨x, -, hx⟩ := h2 c
    exact ⟨x, rep_unique (hrep x) hx⟩
end GlobalTheory.CompanionTheory.AffOmP
