-- Prove2me | solution 1 for GroundTheory.Global.reductionHom_torsionBy_injective_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:35:24.793126+00:00
-- url     : https://prove2.me/submissions/47d04f7b-6a1b-401a-b64b-48fe019e61e8

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Theorems.hex_e1.hex_a1.Thm_GroundTheory_Global_reductionHom_torsionBy_injective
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
theorem _root_.solution {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔮.asIdeal) :
    Function.Injective
      ((reductionHom F W).comp (AddSubgroup.torsionBy (curveK F W).Point n).subtype) :=
  reductionHom_torsionBy_injective F W (residue_natCast_ne_zero 𝔮 hn)
end GroundTheory.Global
