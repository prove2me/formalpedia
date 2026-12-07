-- Prove2me | solution 2 for GlobalTheory.T.pointwiseBounded_of_mem_boundedFactors_monoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:33.178944+00:00
-- url     : https://prove2.me/submissions/bac9b44a-dfe9-4552-b55a-33c2c9a64d31

import Mathlib
import Definitions.hex_4c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoid
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_25.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoidStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_ae.hex_fd.Thm_GlobalTheory_HatNF_BoundedFactors_ptB_of_mem_bmon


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ b ∈ bmon d, PtB P Bs b := by
  first | exact @GlobalTheory.HatNF.BoundedFactors.ptB_of_mem_bmon | exact GlobalTheory.HatNF.BoundedFactors.ptB_of_mem_bmon | (intros; apply GlobalTheory.HatNF.BoundedFactors.ptB_of_mem_bmon <;> assumption)
end _root_.GlobalTheory.T
