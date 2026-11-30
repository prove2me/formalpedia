-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.off_level_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:31:52.466272+00:00
-- url     : https://prove2.me/submissions/87c26d99-c4b3-4b94-bab0-d5a4dd953349

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_used_muAt
import Theorems.hex_c8.hex_7b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_period_ge
import Theorems.hex_12.hex_7b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_nuIn_mem_Sram_of_locLe
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
theorem _root_.solution {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
    {lev : LevelData D} {Xe : ErrX D} {ce : ErrC}
    (hP : PairInt D Dx T) (hE : ErrDefs D L Xe lev K ce) (ht : Ties9 D L X Y c) (hS : c.NuServedDef X Y K)
    (hN : ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
      LocLe (D.plEq w) 0 (L.NuLat u) (MramL D u))
    (hGI : ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
      VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅ → GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hgain : ∀ (w : D.what₂.places.Pl), ∀ j ∈ SizeData₂.lifts D, L.gainD j w ≤ gainS X K (D.what₂.places.resChar w) j)
    (h : Conclusion1 D L X Y K c Dx T lev Xe ce 1) :
    ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
      D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) → ∀ φ : (D.div.Nu u).V, φ ∈ L.NuLat u →
      ∀ F ∈ (D.what₂.Mtilde (D.what₂.muAt w)).carrier, F ∈ D.what₂.V0 (D.what₂.muAt w) →
        ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u (D.what₂.muAt w) (D.jN u φ) F ∧
          (y = 0 ∨ ur D w (L.sg u w) ≤ (vAdd (D.plEq w) y : ℝ)) := by
  intro u w hTne hgne φ hφ Fv hFv hV0
  have hIn : InNP X Y K c u w (D.nuIn u φ) := by
    by_cases hVV : VV X K (aL L) (bL L) (D.what₂.places.resChar w) = ∅
    · exact Or.inr ⟨hVV, nuIn_mem_Sram_of_locLe D L u w φ hφ (hN u w hTne)⟩
    · have hg := hGI u w hTne hVV
      refine Or.inl ⟨hg, (hS u w hg hVV φ).1 ⟨1, fun h1 => (D.plEq w).isPrime.ne_top
        ((Ideal.eq_top_iff_one _).2 h1), by rw [one_smul]; exact hφ⟩⟩
  have hc := h ht hE u w hTne hgne (D.what₂.muAt w) (used_muAt D w) (Dx.Qp_muAt w) _ hIn
  obtain ⟨y, hy1, hy2⟩ := period_ge hP hE.dgam u w hTne φ _ (D.what₂.muAt w) (used_muAt D w)
    (Dx.Qp_muAt w) hc Fv hFv hV0
  refine ⟨y, hy1, hy2.imp id fun h2 => le_trans ?_ h2⟩
  unfold DV.ur
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold SizeData₂.sg totS
  rw [one_mul, add_sub_cancel_right]
  refine Finset.sum_le_sum fun j hj => ?_
  have h3 := hgain w j hj
  rw [show ES L Xe K ce u j w = L.E u j w from (hE.edef u j hj w).symm]
  linarith
end Formalism.MainNotions.WeilJacquetShalikaLaw
