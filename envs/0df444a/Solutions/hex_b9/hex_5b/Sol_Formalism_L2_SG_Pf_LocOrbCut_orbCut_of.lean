-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.orbCut_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:50:47.533907+00:00
-- url     : https://prove2.me/submissions/84160769-c318-48d5-9bd9-6c358801e969

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf
open Classical ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m) (h : FiniteIntegralOrbitSumFormula M a c) :
    OrbCut M a c := by
  intro k V hV0 hV
  obtain ⟨S, hSZ, hoff, hsum⟩ := h
  choose! g hg hgV using hV
  have hne : ∀ O ∉ S, V O = 0 := by
    intro O hO
    by_cases hZ : IsZO M a O
    · rw [hgV O hZ, mul_assoc, hoff O hZ hO (g O) (hg O hZ), mul_zero]
    · exact hV0 O hZ
  have hsumV : ∑ O ∈ S, V O = k * M.BB a c := by
    rw [← hsum g (fun O hO => hg O (hSZ O hO)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun O hO => ?_
    rw [hgV O (hSZ O hO), mul_assoc]
  refine ⟨hsumV ▸ hasSum_sum_of_ne_finset_zero hne, ?_⟩
  exact summable_of_ne_finset_zero (s := S) fun O hO => by rw [hne O hO, norm_zero]
end Formalism.L2.SG.Pf.LocOrbCut
