-- Prove2me | solution 1 for GlobalTheory.Unfold.ClFin.classes_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:02:25.284807+00:00
-- url     : https://prove2.me/submissions/e63993da-94f7-430e-a885-3748343c1e76

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpacesStatement
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteIsometriesFixingBothFramesStabilizingLattiStatement
import Definitions.hex_e9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEqStatement
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeBetweenFrameAndComplementPartsStatement
import Definitions.hex_ba.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasedFlagPairLatticeContainmentStatement
import Definitions.hex_55.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteClassesLatticesFixedFramePartBoundedScaleStatement
import Definitions.hex_e9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalLatticeClassesFiniteLocalOrbits
import Theorems.hex_2d.hex_3f.Thm_GlobalTheory_T_based_flag_pair_lattice_containment
import Theorems.hex_1a.hex_f3.Thm_GlobalTheory_T_finite_classes_lattices_fixedFramePart_boundedScale
import Theorems.hex_1a.hex_a8.Thm_GlobalTheory_T_finite_isometriesFixingBothFrames_stabilizing_lattice
import Theorems.hex_59.hex_21.Thm_GlobalTheory_T_localOrbitLattices_inf_frameSpan_eq
import Theorems.hex_40.hex_8d.Thm_GlobalTheory_T_orbitLattice_between_frameAndComplementParts
import Theorems.hex_52.hex_99.Thm_GlobalTheory_T_totallyPositive_orthogonal_of_two_flagExtendedSpaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.ClFin
namespace GlobalTheory.Unfold.ClFin
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ Λ₀ : LV D, Submodule.IsLattice D.host.E Λ₀ → {h | h ∈ H0 F F' ∧ Formalism.HermitianLatticesTheory.gmap h Λ₀ = Λ₀}.Finite ∧ ∃ S : Finset (LV D), ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ h ∈ (FP p).UW0, LocNG.img h (lattice₂ D Z.M p Λ₀) = lattice₂ D Z.M p Λ) → ∃ Λs ∈ S, ∃ γ ∈ H0 F F', Formalism.HermitianLatticesTheory.gmap γ Λs = Λ := by
  intro D X Y u u' F F' w hw hG Z FP hB hR Λ₀ hΛ₀
  have hpos := GlobalTheory.T.totallyPositive_orthogonal_of_two_flagExtendedSpaces D X Y u u' F F' w hw hG
  refine ⟨GlobalTheory.T.finite_isometriesFixingBothFrames_stabilizing_lattice D F F' hpos Λ₀ hΛ₀, ?_⟩
  obtain ⟨N, hN, hNs⟩ := GlobalTheory.T.orbitLattice_between_frameAndComplementParts D X Y u u' F F' w hw hG Z FP hB hR Λ₀ hΛ₀
  obtain ⟨d, c, hd, hc, hdc⟩ := GlobalTheory.T.based_flag_pair_lattice_containment D X Y u u' F F' w hw hG Z FP hB hR Λ₀ hΛ₀
  obtain ⟨S, hS⟩ := GlobalTheory.T.finite_classes_lattices_fixedFramePart_boundedScale D F F' hpos (Λ₀ ⊓ toO (VS D) (Xplus F ⊔ Xplus F')) N d c hN hd hc
  exact ⟨S, fun Λ hΛ hloc => hS Λ hΛ (GlobalTheory.T.localOrbitLattices_inf_frameSpan_eq D X Y u u' F F' w hw hG Z FP hB hR Λ₀ hΛ₀ Λ hΛ hloc)
    (hNs Λ hΛ hloc) (hdc Λ hΛ hloc).1 (hdc Λ hΛ hloc).2⟩
end GlobalTheory.Unfold.ClFin
