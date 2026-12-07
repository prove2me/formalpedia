-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PsiDeterminantFlag.dt_fl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:54.875505+00:00
-- url     : https://prove2.me/submissions/54f9efca-cd8e-41d1-84c3-47021e9058a5

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_07.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUnipBOfMemUnipotent
import Definitions.hex_48.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PsiDeterminantFlag
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5e.hex_b9.Thm_GlobalTheory_T_localUpperUnipotent_adelic_upperUnipotent
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PsiDeterminantFlag
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.PsiDeterminantFlag
theorem _root_.solution (hG0 : jumpWindows.G0) (hD0 : D0) (w : Pl E)
    (n : GL (Fin k) (w.adicCompletion E)) (hn : n ∈ Iwasawa.unipotent (w.adicCompletion E) k)
    (κ : GL (Fin k) (w.adicCompletion E)) (hκ : κ ∈ GLnLocal.integralGL (w.adicCompletion E) k)
    (l : Fin k → ℤ) :
    Dt (fl k w (n * Iwasawa.torusPow (w.adicCompletion E) k l * κ)) =
      (Ideal.absNorm w.asIdeal : ℝ) ^ (-∑ i, l i) := by
  obtain ⟨_, hmul, _, _, hUU, _, _, _, _, htor, hint⟩ := hD0 E k
  obtain ⟨_, _, hci, hcl, hcl', -⟩ := hG0 E k
  have h1 : Dt (fl k w n) = 1 := by
    obtain ⟨t1, t2, -⟩ := GlobalTheory.T.localUpperUnipotent_adelic_upperUnipotent E k w n (fun i j hij => hn.1 hij) hn.2
    exact hUU 0 _ ⟨t1, t2, fun i c hc => absurd hc (Nat.not_lt_zero _)⟩
  have h2 : Dt (fl k w κ) = 1 := by
    refine hint _ (hci w κ) fun v => ?_
    by_cases hv : v = w
    · subst hv; rw [hcl]; exact hκ
    · rw [hcl' w v κ hv]; exact one_mem _
  rw [map_mul, map_mul, hmul, hmul, h1, h2, htor, one_mul, mul_one]
end PositivityTheory.AdelicQuotientData.PsiDeterminantFlag
