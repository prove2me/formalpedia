-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.linkIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:38:39.136557+00:00
-- url     : https://prove2.me/submissions/65641fd9-b326-4db9-bba2-93ce3178b376

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
import Theorems.hex_56.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_tiesF_of_ties
import Theorems.hex_8b.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_curveLinks_of
import Theorems.hex_b2.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_hecke_compatibility_of_groups
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_2c.hex_b1.Thm_Formalism_MainNotions_GlobalTheoryTheory_gram0Def
import Theorems.hex_c9.hex_62.Thm_Formalism_MainNotions_StandardLattice_column_lemma_family_of_definite
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven
import Theorems.hex_c0.hex_50.Thm_Formalism_MainNotions_flipTwoThree_stabiliser_family_of_column_lemma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
attribute [instance] CurveObj.nf
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C3 C22 : ℝ) (O : GlobalObjF Fm) (hT : GlobalTiesF O) (hK : GlobalChoicesF O)
    (hC : GlobalClaimsF O C22) (hF3 : StandardLattice.FamilyTheoremThreeAdmitted Fm)
    (s59 : ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, UnusedSlot33.division_rows_rational_lattice (Fm.D x i)) (s24 : StandardLattice.KudlaFamilyStatement Fm C3) :
    StandardLattice.TiesF Fm ∧
    (∀ x (i : Fm.Ix x), ∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ)) ∧
    (∀ x (i : Fm.Ix x), ThFree (Fm.D x i)) ∧
    (∀ x (i : Fm.Ix x), ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C22) ∧
    flipTwoThree.admF7 Fm ∧
    (∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u)) ∧
    (∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) := by
  have tVol : StandardLattice.TiesF Fm := tiesF_of_ties hT
  obtain ⟨C₅, h59a⟩ := UnusedSlot33.field_lemmas_except_seven
  have h59 : UnusedSlot33.ConclusionOnFamily Fm 100 C₅ := fun x hx i => by
    obtain ⟨p1, p2, p3, p4, p5, p5c, p6, p8⟩ := h59a (Fm.D x i) (Fm.L x i).sc
    exact ⟨p1, p2, p3, p4, p5, p5c, p6, s59 x hx i, p8⟩
  have h24 := s24 ⟨hF3, StandardLattice.column_lemma_family_of_definite Fm 100 C₅ h59 (fun _ _ => gram0Def _)⟩ tVol
  have h4p : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev :=
    fun x hx i => (h24.2.2.2.2.2.1 x hx i).2.2.2.1
  obtain ⟨a0, hStab⟩ := flipTwoThree.stabiliser_family_of_column_lemma Fm 100 C₅ h59 h4p
  refine ⟨tVol, fun x i => (curveLinks_of hT hK hC x i).1, fun x i => (curveLinks_of hT hK hC x i).2.1,
    fun x i => (curveLinks_of hT hK hC x i).2.2, ⟨0, fun x _ hx i => hK.kRat x hx i⟩, ?_,
    ⟨Fm.x1 + 1, fun x hx i u => hecke_compatibility_of_groups hT hC x (by linarith) i u⟩⟩
  refine ⟨max a0 (Fm.x1 + 1), fun x hx i u => ?_⟩
  have h1 : Fm.x1 < x := by have := le_trans (le_max_right a0 (Fm.x1 + 1)) hx; linarith
  exact (hC.pend x h1 i).colVal (hStab x (le_trans (le_max_left _ _) hx) h1 i) u
end Formalism.L2.GlobalTheoryTheory
