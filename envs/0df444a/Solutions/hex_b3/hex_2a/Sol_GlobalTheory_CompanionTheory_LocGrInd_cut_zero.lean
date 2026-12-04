-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrInd.cut_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:13.117966+00:00
-- url     : https://prove2.me/submissions/5aad7784-64af-4bee-a76c-dc7894e3acb8

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_7b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltrationStatement
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrameStatement
import Definitions.hex_d1.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycleStatement
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelationStatement
import Definitions.hex_ec.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
import Theorems.hex_74.hex_62.Thm_GlobalTheory_CompanionTheory_LocGrInd_rep_iff
import Theorems.hex_7e.hex_7d.Thm_GlobalTheory_CompanionTheory_LocGrInd_adjB
import Theorems.hex_ac.hex_19.Thm_GlobalTheory_CompanionTheory_LocGrInd_pull_cls
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_46.hex_a2.Thm_CrystallineSemistableComparison_Pb_Cut_criterion_truncation
import Theorems.hex_b5.hex_44.Thm_CrystallineSemistableComparison_Pb_Cut_grConst_1
import Theorems.hex_2a.hex_ba.Thm_CrystallineSemistableComparison_Pb_Cut_isFil_1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrInd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ} (Q : Poly Φ) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T) {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.LocGrInd
theorem _root_.solution (IH : St d) (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (r : ℤ) (hQ : ∀ r' ≤ r + 1, Q.Crit Fil r') {j q : ℕ}
    (hr : r = j + q) (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D)
    (h : (Jm Q E σ Fil r).pull j ((CH.cx _).cls _ (d_fsS Q E σ hF hc r hQ hr x hx)) = 0) :
    ∀ I, x I ∈ (Fil ((q : ℤ) + 1)).S E.D := by
  rw [← pull_cls Q E σ hF hc r hQ hr x hx] at h
  have h0 := (adjB Q E σ Fil r j).1 (h.trans (map_zero _).symm)
  exact ((IH (Cut.Q1 Q) (Cut.isFil_1 hF) (Cut.E1 E) Cut.can (Cut.grConst_1 hc) r
    (fun r' h => Cut.criterion_truncation Q (hQ r' h)) j).2 q hr).2 x hx
    ((rep_iff (Cut.isFil_1 hF) (Cut.E1 E) Cut.can hr x hx _).2 ⟨d_cfs Q E hF hc r hQ hr x hx, h0.symm⟩)
end GlobalTheory.CompanionTheory.LocGrInd
