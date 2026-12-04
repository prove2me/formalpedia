-- Prove2me | solution 1 for GlobalTheory.OffIdem.exists_eq_mul_of_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:56.098476+00:00
-- url     : https://prove2.me/submissions/6418ab00-9d37-4496-a9a3-4fca7fe24eaa

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_5c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLattice
import Theorems.hex_49.hex_e7.Thm_GlobalTheory_OffIdem_exists_common
import Theorems.hex_e7.hex_50.Thm_GlobalTheory_IdemRes_exists_eq_mul_of_resS_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OffIdem
namespace GlobalTheory.OffIdem
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (P : Finset (Formalism.L2.DIV.Pl E)) (ε : Formalism.L2.Herm.intAf F E) (hε : ε * ε = ε)
    (h : ∀ PP ∈ P, ∃ a : Formalism.L2.Herm.intAf F E, Formalism.L2.DIV.resS F PP a = 1 ∧ a * ε = 0) :
    ∃ x : 𝓞 E, x ≠ 0 ∧ (∀ PP ∈ P, x ∈ PP.asIdeal) ∧ ∃ s, ε = s * Formalism.L2.DIV.oToS F E x :=
  exists_common (Formalism.L2.DIV.oToS F E) (fun PP : Formalism.L2.DIV.Pl E => PP.asIdeal) _ hε P fun PP hPP => by
    refine GlobalTheory.IdemRes.exists_eq_mul_of_resS_ne_one PP _ hε fun hne => ?_
    have := PP.isPrime
    obtain ⟨a, ha1, h0⟩ := h PP hPP
    have h3 := congrArg (Formalism.L2.DIV.resS F PP) h0
    rw [RingHom.map_mul, ha1, hne, RingHom.map_zero, one_mul] at h3
    exact one_ne_zero h3
end GlobalTheory.OffIdem
