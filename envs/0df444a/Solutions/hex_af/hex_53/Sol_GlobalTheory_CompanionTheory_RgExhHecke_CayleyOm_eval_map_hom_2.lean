-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgExhHecke.CayleyOm.eval_map_hom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:19.186938+00:00
-- url     : https://prove2.me/submissions/a30560e8-23ba-4047-a644-04e6ebec61f8

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_58.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.REAL CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.CayleyOm
variable {A : Type*} [Ring A] [Algebra ℂ A]
theorem solution {B : Type*} [Ring B] (f : A →+* B) (p : A[X]) (x : A) :
    (p.map f).eval (f x) = f (p.eval x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
