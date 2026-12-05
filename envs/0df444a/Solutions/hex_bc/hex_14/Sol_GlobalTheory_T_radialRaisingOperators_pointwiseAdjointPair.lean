-- Prove2me | solution 1 for GlobalTheory.T.radialRaisingOperators_pointwiseAdjointPair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:37:40.685424+00:00
-- url     : https://prove2.me/submissions/e3f5d1f6-1451-4c3f-9d2e-b274599bb869

import Mathlib
import Definitions.hex_5a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialRaisingOperatorsPointwiseAdjointPair
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialRaisingOperatorsPointwiseAdjointPairStatement
import Theorems.hex_fa.hex_03.Thm_GlobalTheory_HatNF_RaiseAdj_ptAdj_SS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ l ∈ Finset.Icc 1 (P.k - 1), PtAdj P Bs (d.SS l) := by
  first | exact @GlobalTheory.HatNF.RaiseAdj.ptAdj_SS | exact GlobalTheory.HatNF.RaiseAdj.ptAdj_SS | (intros; apply GlobalTheory.HatNF.RaiseAdj.ptAdj_SS <;> assumption)
