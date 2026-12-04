-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.good_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:06.888479+00:00
-- url     : https://prove2.me/submissions/17222809-495b-44de-b116-33bccfa87ef9

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2d.hex_f5.Thm_GlobalTheory_LevSplit_swapAE_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
namespace GlobalTheory.FinAdIdent
theorem _root_.solution {P : Pl D.host.E} {e : Formalism.L2.Theta.AE D} (he : e * e = e) (ht : GlobalTheory.IdemSupport.Comparison₂ P e) {N : ℕ}
    (hN : (N : 𝓞 D.host.E) ∉ P.asIdeal) : Good N (finPart D e) := by
  have x0 : (N : 𝓞 D.host.E) ≠ 0 := fun h0 => hN (h0 ▸ P.asIdeal.zero_mem)
  refine ⟨by rw [← RingHom.map_mul, he], ⟨_, GlobalTheory.LevSplit.swapAE_int (not_not.1 fun hn => hN ((ht _ x0).2 hn))⟩, ?_⟩
  have e1 : (N : EAf D) = GlobalTheory.LevSplit.finSw D (incA D ((N : 𝓞 D.host.E) : D.host.E)) := by
    rw [← map_natCast (GlobalTheory.LevSplit.finSw D), ← map_natCast (incA D)]; rfl
  show GlobalTheory.LevSplit.finSw D (e * incA D (((N : 𝓞 D.host.E) : D.host.E)⁻¹)) * _ = GlobalTheory.LevSplit.finSw D e
  have : ((N : 𝓞 D.host.E) : D.host.E) ≠ 0 := fun h => x0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  rw [e1, ← RingHom.map_mul, mul_assoc, ← RingHom.map_mul, inv_mul_cancel₀ this, RingHom.map_one, mul_one]
end GlobalTheory.FinAdIdent
