-- Prove2me | solution 1 for GroundTheory.Global.eq_of_reductionHom_eq_of_nsmul_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:10.20714+00:00
-- url     : https://prove2.me/submissions/b2388cc3-d1d9-4628-9377-8302dfe7abee

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Theorems.hex_91.hex_93.Thm_GroundTheory_Global_eq_of_reductionHom_eq_of_nsmul
import Theorems.hex_38.hex_d7.Thm_GroundTheory_Global_residue_natCast_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
open NumberField IsDedekindDomain
variable {F : Type*} [Field F] [NumberField F] (𝔮 : HeightOneSpectrum (𝓞 F))
  (W : WeierstrassCurve (𝔮.valuationSubringAtPrime F)) [W.IsElliptic] [DecidableEq F]
  [DecidableEq (ResidueField (𝔮.valuationSubringAtPrime F))]
namespace GroundTheory.Global
theorem _root_.solution {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔮.asIdeal)
    {P Q : (curveK F W).Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (h : reductionHom F W P = reductionHom F W Q) : P = Q :=
  eq_of_reductionHom_eq_of_nsmul F W (residue_natCast_ne_zero 𝔮 hn) hP hQ h
end GroundTheory.Global
