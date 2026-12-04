-- Prove2me | solution 1 for GlobalTheory.GalOne.ClassConj.absNorm_cP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:41:30.558534+00:00
-- url     : https://prove2.me/submissions/c5651fc0-2088-4d93-8ef4-6729bc7ec646

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
import Definitions.hex_ff.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormSqOfMulConjEqDifferentIdeal
import Definitions.hex_37.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorSixth
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_40.hex_89.Thm_GlobalTheory_IdemSupport_cO_cO
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c4.hex_6b.Thm_GlobalTheory_absNorm_map_ringEquiv_self
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalOne GlobalTheory.GalOne.ClassConj
open Formalism.L2.JoinChr Formalism.L2.Host
variable {D : D7}
namespace GlobalTheory.GalOne.ClassConj
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 D.host.E)) :
    Ideal.absNorm (GlobalTheory.IdemSupport.cP Q).asIdeal = Ideal.absNorm Q.asIdeal := by
  have e : (GlobalTheory.IdemSupport.cP Q).asIdeal = Q.asIdeal.map (GlobalTheory.IdemSupport.cO D).toRingHom := by
    ext x
    rw [GlobalTheory.IdemSupport.mem_cP]
    constructor
    · intro h
      have := Ideal.mem_map_of_mem (GlobalTheory.IdemSupport.cO D).toRingHom h
      rwa [show (GlobalTheory.IdemSupport.cO D).toRingHom (GlobalTheory.IdemSupport.cO D x) = x from GlobalTheory.IdemSupport.cO_cO x] at this
    · intro h
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_of_equiv (GlobalTheory.IdemSupport.cO D) x).1 h
      rwa [GlobalTheory.IdemSupport.cO_cO]
  rw [e]
  exact GlobalTheory.absNorm_map_ringEquiv_self _ _
end GlobalTheory.GalOne.ClassConj
