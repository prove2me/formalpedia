-- Prove2me | solution 1 for GlobalTheory.VecInv.Vac.unramAt_of_unrOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:25.510841+00:00
-- url     : https://prove2.me/submissions/33d2f8bb-1d75-40cb-a651-3dcf5897951e

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_a5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosedSubgroupOfLocalStabilizerPairsStatement
import Definitions.hex_f1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplitStatement
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacterStatement
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Theorems.hex_10.hex_76.Thm_GlobalTheory_VecInv_Vac_infPart_place
import Theorems.hex_de.hex_cc.Thm_GlobalTheory_VecInv_Vac_mul_eq_self_of_orthogonal_supported_sub_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VecInv GlobalTheory.VecInv.Vac
variable {D : D7}
namespace GlobalTheory.VecInv.Vac
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (h : IsPlaceIdem D v ε) {a : AE D}
    (ha : algebraMap (AF D.host.F) (AE D) ε * a = 0) {χ : (AE D)ˣ →* Circle} (hχ : UnrOff a χ) : UnramAt ε χ := by
  intro x hx hfin hfin'
  refine hχ x ?_ hfin hfin' (mul_eq_self_of_orthogonal_supported_sub_one ha hx)
  have h0 : infPart D ((x : AE D) - 1) = 0 := by
    rw [← hx, map_mul, infPart_place h, zero_mul]
  rw [map_sub, map_one, sub_eq_zero] at h0
  exact h0
end GlobalTheory.VecInv.Vac
