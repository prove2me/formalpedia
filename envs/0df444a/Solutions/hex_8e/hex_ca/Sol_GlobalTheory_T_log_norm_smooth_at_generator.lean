-- Prove2me | solution 1 for GlobalTheory.T.log_norm_smooth_at_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:29.908604+00:00
-- url     : https://prove2.me/submissions/86331791-45e3-418e-b9d1-2cd6aabf8344

import Mathlib
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSmoothAtGenerator
import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLineBundleInduced
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExists
import Definitions.hex_69.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSmoothAtGeneratorStatement
import Theorems.hex_38.hex_cb.Thm_GlobalTheory_Mean4O_LnNSmooth_cInfAt_lnN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (Δ : Y.Dv) (m : (cxSt F).Met Y σ Δ), (cxSt F).mSmooth Y σ Δ m → ∀ (f : Y.Fn) (z0 : Pts Y σ), Δ.GeneratesAt (under z0) f → CInfAt (fun z => lnN m f z) z0 := by
  first | exact @GlobalTheory.Mean4O.LnNSmooth.cInfAt_lnN | exact GlobalTheory.Mean4O.LnNSmooth.cInfAt_lnN | (intros; apply GlobalTheory.Mean4O.LnNSmooth.cInfAt_lnN <;> assumption)
end _root_.GlobalTheory.T
