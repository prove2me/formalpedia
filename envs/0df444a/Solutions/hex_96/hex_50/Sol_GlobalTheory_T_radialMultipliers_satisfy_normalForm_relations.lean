-- Prove2me | solution 1 for GlobalTheory.T.radialMultipliers_satisfy_normalForm_relations
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:38:45.594657+00:00
-- url     : https://prove2.me/submissions/1add0cd3-110c-4f41-aeeb-03907e4cf3cf

import Mathlib
import Definitions.hex_18.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelations
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelationsStatement
import Theorems.hex_03.hex_90.Thm_GlobalTheory_HatNF_MulRelActual_mulRel_actual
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
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ (φ : ℝ → ℝ) (W : ℕ → Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')), LE.SmoothLog φ → IsMulG P Bs φ W → MulRel d.L (fun q => Q.mkP (W q) (W q)) := by
  first | exact @GlobalTheory.HatNF.MulRelActual.mulRel_actual | exact GlobalTheory.HatNF.MulRelActual.mulRel_actual | (intros; apply GlobalTheory.HatNF.MulRelActual.mulRel_actual <;> assumption)
