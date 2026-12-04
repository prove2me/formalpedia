-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TowerModel.ofReal_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:17.779241+00:00
-- url     : https://prove2.me/submissions/952c9a42-0563-47f3-8017-bff78d2f67d5

import Mathlib
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopMultAndExtVInjective
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OntoOfSurjectiveDescents
import Theorems.hex_d2.hex_d1.Thm_GlobalTheory_Core_Rk_TowerModel_levAt_is
import Theorems.hex_3e.hex_15.Thm_GlobalTheory_Core_Rk_TowerModel_isIo_ofEq
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TowerModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000
namespace GlobalTheory.Core.Rk.TowerModel
theorem _root_.solution (R : RealDat D A Ks) (hT : R.TopMult) (hl : R.toLevCh.Is A.μ0) (hm : R.IsModels) (hc : R.IsChain) :
    (ofReal R hT A.μ0).Is :=
  { chars := levAt_is hl
    inf := hm.inf
    std := (hc.ωX A.μ0).std
    νY := hm.νY A.μ0
    νY' := hm.νY' A.μ0
    νX := hm.νX A.μ0
    ωY := hc.ωY A.μ0
    ωX := hc.ωX A.μ0
    vY := hc.vY A.μ0
    vX := hc.vX A.μ0
    ptY := hc.ptY A.μ0
    ptX := hc.ptX A.μ0
    ItY := hc.ItY A.μ0
    ItX := hc.ItX A.μ0
    ioY := hc.ioY A.μ0
    ioX := isIo_ofEq (hT A.μ0).symm (hc.ioX A.μ0) }
end GlobalTheory.Core.Rk.TowerModel
