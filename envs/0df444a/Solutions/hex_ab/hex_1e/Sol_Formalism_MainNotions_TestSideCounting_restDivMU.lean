-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restDivMU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:40:13.69613+00:00
-- url     : https://prove2.me/submissions/ced644fb-57fd-4792-9a33-f73f6a8323fd

import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_db.hex_e6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_level_degree_nonneg
import Theorems.hex_93.hex_3e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_numeric_symbol_bound_real
import Theorems.hex_77.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_divisions_le_bound
import Theorems.hex_2a.hex_8e.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_mem
import Theorems.hex_4a.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_nonW_of
import Theorems.hex_c3.hex_e3.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_segment


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hE : FieldMultidegreeDivisibility) : ∃ C : ℝ, 1 ≤ C ∧ (RestGeomU → RestDivMU C (C + 1) C) := by
  obtain ⟨C, hC, H⟩ := numeric_symbol_bound_real
  refine ⟨C, hC, fun hGeom => ?_⟩
  intro p n' r K _ _ _ _ O _ _ _ _ X deg a Y c0 c'' cStar Dd hII j dd hdd P hP
  obtain ⟨d', d'', A, G, Mx, hA, hG, hsum, hW, hCM, hth, rfl⟩ := hP
  have hp := X.hH.1
  have hr := X.hH.2.1
  have hn := X.hH.2.2.2.2
  have hdeg : ∀ s ∈ X.Fr.TT, (a : ℝ) ≤ deg s ∧ (deg s : ℝ) ≤ 2 * a := by
    have hII' := hII
    unfold Formalism.MainNotions.SourceCleaning.HypII at hII'
    obtain ⟨_, _, g3, _⟩ := hII'
    intro s hs
    obtain ⟨h1, h2⟩ := g3 s hs
    have h0 : (0 : ℝ) ≤ (c'' : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hms : (X.Fr.letters j).card * X.m1 (cPrime n' r X.Fr.TT.card c0 c'' cStar) +
      X.m2 (cPrime n' r X.Fr.TT.card c0 c'' cStar) ≤
      mStar p X.Fr (r + K) X.N₁ (p ^ X.G') (cPrime n' r X.Fr.TT.card c0 c'' cStar) := by
    unfold Ctx.m1 Ctx.m2 Ctx.Q
    exact segment_divisions_le_bound p X.Fr (r + K) X.L₁ X.N₁ (p ^ X.G') _ X.hV j
  refine dv_segment hE X.hV hn (by omega) j _ _ _ hms dd d' d'' A G Mx hA hG hW hCM
    (fun b => by have := hsum b; omega) ?_
  intro i hiW
  cases hv : valS (LLs X.Fr j).toLetters {y | y < i} A with
  | top => exact le_top
  | coe z =>
    have h1 := hth i hiW z hv
    have hB := hGeom p n' r X.Fr X.L₁ X.N₁ hp hr hn X.hV deg a hdeg j dd hdd _ (dv_nonW_of j i hiW)
    obtain ⟨_, h2⟩ := H n' r p X.Fr (r + K) X.L₁ X.N₁ X.G' deg a Y c0 c'' cStar Dd hp hr X.hV hII X.hT j _
      (dv_eL_mem X.Fr j i) hiW
    obtain ⟨h3, _⟩ := h2 _ (z : ℝ) hB h1
    have h0 := level_degree_nonneg p X.Fr deg j (eL X.Fr j i)
    have h4 : ((∑ y ∈ (X.Fr.letters j).filter
        (fun y => Even y ∧ y < eL X.Fr j i ∧ ∀ l < r, y ≠ Arow X.Fr (eL X.Fr j i) l), dd y : ℕ) : ℝ) +
        (mStar p X.Fr (r + K) X.N₁ (p ^ X.G') (cPrime n' r X.Fr.TT.card c0 c'' cStar) : ℝ) ≤ (z : ℝ) := by
      linarith
    exact WithTop.coe_le_coe.2 (by exact_mod_cast h4)
end Formalism.MainNotions.TestSideCounting
