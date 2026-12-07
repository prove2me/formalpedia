-- Prove2me | solution 1 for GlobalTheory.SingleDatum.BasePair.unramAt_of_unramOutside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:09.167791+00:00
-- url     : https://prove2.me/submissions/6719f506-31f4-4b97-99d6-63b6124a9ffa

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasInfExpMulOfIsOpenKer
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_20.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ConstantUniqueOfEqProduct
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_9b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramAtOfUnramOutside
import Theorems.hex_af.hex_45.Thm_GlobalTheory_SingleDatum_BasePair_split_mul_nonSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemAt
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SingleDatum GlobalTheory.SingleDatum.BasePair
variable {D : D7}
namespace GlobalTheory.SingleDatum.BasePair
theorem _root_.solution {χ : (AE D)ˣ →* Circle} {Q : Finset (Formalism.L2.DIV.Pl D.host.E)} (hs : GlobalTheory.ExportSeries.SplitSet Q)
    (hu : GlobalTheory.ExportSeries.UnramOutside χ Q) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
    (hv : GlobalTheory.WeilParts.NonSplitAt D v ε) : GlobalTheory.WeilParts.UnramAt ε χ := by
  intro x hx i1 i2
  have hinf : infPart D (algebraMap (AF D.host.F) (AE D) ε) = 0 := by
    obtain ⟨α, rfl, -⟩ := hv.1
    exact TensorProduct.zero_tmul _ _
  have hx1 : infPart D (x : AE D) = 1 := by
    have := congrArg (infPart D) hx
    rw [map_mul, hinf, zero_mul, map_sub, map_one] at this
    exact sub_eq_zero.1 this.symm
  refine hu x hx1 i1 i2 ?_
  have h0 : (idem Q + cA D (idem Q)) * algebraMap (AF D.host.F) (AE D) ε = 0 := by
    rw [idem, map_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_eq_zero fun PP hPP => split_mul_nonSplit (hs.isIdemAt hPP).1 hv
  calc (idem Q + cA D (idem Q)) * (x : AE D)
      = (idem Q + cA D (idem Q)) * algebraMap (AF D.host.F) (AE D) ε * ((x : AE D) - 1) + (idem Q + cA D (idem Q)) := by
        rw [mul_assoc, hx]; ring
    _ = idem Q + cA D (idem Q) := by rw [h0, zero_mul, zero_add]
end GlobalTheory.SingleDatum.BasePair
