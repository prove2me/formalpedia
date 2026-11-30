-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:13.241543+00:00
-- url     : https://prove2.me/submissions/cdeed82d-396a-4366-a4e6-3ea7df159b32

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_c4.hex_45.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_contra
import Theorems.hex_f9.hex_bf.Thm_Formalism_MainNotions_G_GLWeightTheory_contravariant_orthogonality_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r)
    (hRep : IsGLRep (subOps K Lt S φ)) (lam mu : Fin n → ℤ) (h : lam ≠ mu)
    (x : MvPolynomial (Fin N × Fin r) K) (hx : x ∈ isoSub (subOps K Lt S φ) lam)
    (y : MvPolynomial (Fin N × Fin r) K) (hy : y ∈ isoSub (subOps K Lt S φ) mu) :
    fockBilinear K (Fin N × Fin r) x y = 0 :=
  contravariant_orthogonality_holds K _ n _ hRep (fockBilinear K (Fin N × Fin r)) (fun a b F G => subOps_contra Lt S φ a b F G) lam mu h x hx y hy
end Formalism.MainNotions.G.CountingStatementReduction
