-- Prove2me | solution 1 for GlobalTheory.Survey.ClusteredLetterwiseBoxes.frozenCD_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:15:57.693505+00:00
-- url     : https://prove2.me/submissions/9783e9a4-b94a-441d-bafc-0499be84de42

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
import Theorems.hex_02.hex_aa.Thm_Formalism_MainNotions_N_nLet_neZero
import Theorems.hex_20.hex_ea.Thm_GlobalTheory_HTW_Rec_existsUnique_over
import Theorems.hex_be.hex_9a.Thm_GlobalTheory_HTW_RecS_Model_exists_lattices
import Theorems.hex_6d.hex_0c.Thm_GlobalTheory_HTW_RecS_exists_primitiveRoot_of_good
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_HTW_RecS_settingC_of_wordsAT
import Theorems.hex_8e.hex_74.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_base_of
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_hB_le
import Theorems.hex_60.hex_b8.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_nt_or_allThick
import Theorems.hex_61.hex_b8.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_recS_isTwistedDual_of_isTwistedDual
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec
variable {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
theorem solution (h : RecS.JointCD L HW) (h1 : InertUnr D (D.nd.l i))
    (hP : RecS.PtIn i r ρ π) : LocalRepresentationCongruenceCondition L HW i r ρ π := by
  classical
  intro w hw
  refine ⟨(h i h1 r ρ π hP w hw).1, fun Cx hG => ?_⟩
  obtain ⟨Wd, hB, -, h11, hX, hor⟩ := (h i h1 r ρ π hP w hw).2 Cx hG
  have nz : NeZero (RecS.nLet i w hw) := nLet_neZero i w hw
  have nt : Rec.WordsNT Wd → Formalism.MainNotions.N.WordsNT (toDat Wd) := by
    rintro ⟨⟨-, -, s1, s2, s3, s4⟩, ha, hn, h3⟩
    refine ⟨s4, s1, s2, s3, hn, fun a => ⟨?_, h3 a⟩⟩
    change Wd.up (a + 1) ≠ Wd.up a
    rw [ha a]; cases Wd.up a <;> simp
  refine ⟨toDat Wd, base_of L HW i r ρ π hB,
    ⟨fun a => (hX.box_le a).trans (by have := hB_le L; linarith), hX.nt, hX.b_lo, hX.b_hi⟩, ?_⟩
  rcases hor with hN | ⟨d, hA, -⟩
  · exact Or.inl (nt hN)
  rcases nt_or_allThick _ d Wd hB.num.thick_or hA with hN | hall
  · exact Or.inl (nt hN)
  obtain ⟨T₁, T₂, F, t1, t2, hF, -⟩ := RecS.Model.exists_lattices i r ρ π w hw Cx hP
  have hS := RecS.settingC_of_wordsAT L HW i r ρ π w hw Cx hG Wd d h11 hB hA nz T₁ T₂ F t1 t2 hF
  have hp : ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw).p = D.nd.l i := (D.loc _).PD_p _
  refine Or.inr ⟨⟨RecS.exists_primitiveRoot_of_good hG, fun T hT a τ hτ => ?_⟩, d, hA.1, fun a => ?_, hall,
    fun a => ?_, hS.2.2.2.2.2.2.2.2.2⟩
  · have := (D.nbr i w hw).Kw.2
    letI ft : Fintype (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥Cx.LL.1) := Fintype.ofFinite _
    have h := (hB.t2 T (recS_isTwistedDual_of_isTwistedDual i ρ π hT)).2 ft a
    unfold TruncatedSeriesCountingBounds.lowCount at h
    have hfil : (Finset.univ.filter (fun τ' => Formalism.MainNotions.LiftingTheory.Over (RecS.WW HW i w hw Cx hG) τ' a)) = {τ} := by
      ext τ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h' => (existsUnique_over _ _ _ (RecS.WW HW i w hw Cx hG) hB.unram a).unique h' hτ, fun h' => h' ▸ hτ⟩
    rw [hfil, Finset.sum_singleton] at h
    exact h
  · change Wd.up a = true ↔ _
    rw [hA.2.1 a]; simp only [decide_eq_true_eq]; omega
  · have := hS.2.2.2.2.2.2.2.2.1 a
    rw [hp] at this
    exact this
