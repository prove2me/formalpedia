-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_count_f72e42390387
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:18.52663+00:00
-- url     : https://prove2.me/submissions/a79a768e-57b2-489f-981a-8d2ef20530fa

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_9f.hex_50.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_fibre_le_21e0c3964191
import Theorems.hex_57.hex_e1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_mean_real_5934b034baac
import Theorems.hex_28.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A Ad C : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hC3 : UnitaryVolumeMass.MeanFlagPairCount D large₂ u u' C' Cl Cg cb Cu cT CT C0 A Ad C) (Z' Z'' : GramM D) (hZ' : RelZ D Z') (hZ'' : RelZ D Z'')
    (s : ℕ) (hs : 2 ≤ s) (hsk : s ≤ D.R.k) (De : ℝ) (hDe1 : 1 ≤ De)
    (hDe2 : De ≤ (HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'') ^ Ad) (hB : 0 ≤ wordSublatticeTripleBound D large₂ u C Z' Z'' s De)
    (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧ D.s.s0 p = s ∧ pairDeterminant X p ≤ De) :
    ∑ p ∈ S, X.wRow p ≤ massRows D Y.F0 Y.what₂ * wordSublatticeTripleBound D large₂ u C Z' Z'' s De := by
  have hM := hC3 hH Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero Y.what₂ Y.isRows Z' Z'' hZ' hZ'' s hs hsk De hDe1 hDe2
  rw [rows_sum_wRow Y S]
  refine rows_mean_real Y.F0 Y.what₂ _ _ hB hM (fun Λ => (S.filter (fun p => X.abelian₂ (D.s.pfst p) = Λ)).card)
    (fun Λ _ => ?_)
  refine rows_fibre_le Y Z' Z'' s De Λ _ (fun p hp => ?_)
  obtain ⟨hpS, hpΛ⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS p hpS
  exact ⟨hpΛ, h1, h2, h3, h4, h5, h6⟩
end Formalism.MainNotions.BridgeLemma₂
