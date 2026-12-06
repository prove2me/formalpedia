-- Prove2me | solution 1 for GlobalTheory.LevelCompare.coeffForm_iff_latticeAtLevels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:27:13.690276+00:00
-- url     : https://prove2.me/submissions/34c0a188-d9f3-4925-8b78-a80df763fb5c

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_LevelCompare_coeffForm_iff_spans
import Theorems.hex_85.hex_e1.Thm_GlobalTheory_LevelCompare_latticeAtLevels_iff_upToLevel
import Theorems.hex_de.hex_da.Thm_GlobalTheory_LevelCompare_mid_iff
import Theorems.hex_0f.hex_70.Thm_GlobalTheory_LevelCompare_pt_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
section Local
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) {K : FinExt l} {s : ℕ}
  {LL : FinExt l} (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
  (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
set_option maxHeartbeats 1000000
theorem upToLevel_iff (ht : LocTied l P AI) (hT : IsCrys (P.PD K) T.ρ) :
    p4 (H.W K s LL h) (GlobalTheory.NL.Pt H h) T ↔ UpToLevel H h T := by
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  refine (coeffForm_iff_spans _ T hT _ fun i ζ τ => mid_iff H h T i ζ ht hT τ).trans ?_
  rw [P.PD_p, H.W_s]
  refine forall₂_congr fun i ζ => and_congr_right' ⟨fun g τ hτ => g _ ((pt_iff H h i ζ _).2 ⟨τ, hτ, rfl⟩), ?_⟩
  intro g τ hτ
  obtain ⟨τs, h1, rfl⟩ := (pt_iff H h i ζ _).1 hτ
  exact g τs h1
end Local
end GlobalTheory.LevelCompare
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (C : CmpOf D.loc D.locA HW F) :
    P4 D HW F C ↔ ∀ (l : ℕ) [Fact l.Prime], LatticeAtLevels l (D.loc l) (D.locA l) (HW l) (F l) (C l) := by
  constructor
  · intro g l _
    exact (latticeAtLevels_iff_upToLevel (HW l) (C l)).2 fun K s LL h T hT =>
      (upToLevel_iff (HW l) h T (D.locT l) hT).1 (g l K s LL h T hT)
  · intro g l _ K s LL h T hT
    exact (upToLevel_iff (HW l) h T (D.locT l) hT).2
      ((latticeAtLevels_iff_upToLevel (HW l) (C l)).1 (g l) K s LL h T hT)
