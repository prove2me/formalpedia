-- Prove2me | solution 1 for GlobalTheory.TwistPull.pull_eq_of_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:27:47.28153+00:00
-- url     : https://prove2.me/submissions/d3e6ad89-7cc9-48a1-b473-742554d89629

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsResOfTameAt
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharUnramifiedOutsideOfLPowerGaloisCharStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinPullbackIsGoodTwistOfAnticyclotomicTame
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_TwistPull_eq_one_of_forall_char
import Theorems.hex_96.hex_24.Thm_GlobalTheory_TwistPull_finite_range
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_66.hex_c5.Thm_GlobalTheory_SeriesTie_Recip_pull_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open GlobalTheory GlobalTheory.TwistPull
variable {D : D7} {Ω : Type} [Field Ω] [Algebra D.host.E Ω]
variable [IsTopologicalGroup (G D.host.E Ω)] [CompactSpace (G D.host.E Ω)]
namespace GlobalTheory.TwistPull
theorem _root_.solution (a : Recip D Ω) {A : Type} [CommGroup A] {φ : G D.host.E Ω →* A}
    (hφ : IsOpen (φ.ker : Set (G D.host.E Ω))) {x y : (AE D)ˣ}
    (h : ∀ f : φ.range →* ℂˣ, a.pull (f.comp φ.rangeRestrict) x = a.pull (f.comp φ.rangeRestrict) y) :
    a.pull φ x = a.pull φ y := by
  haveI := finite_range hφ
  have h0 : IsOpen (φ.rangeRestrict.ker : Set (G D.host.E Ω)) := by rw [MonoidHom.ker_rangeRestrict]; exact hφ
  have e1 : φ = φ.range.subtype.comp φ.rangeRestrict := MonoidHom.ext fun _ => rfl
  have e : a.pull φ = φ.range.subtype.comp (a.pull φ.rangeRestrict) := by
    conv_lhs => rw [e1]
    exact a.pull_comp h0 _
  have key : a.pull φ.rangeRestrict x * (a.pull φ.rangeRestrict y)⁻¹ = 1 := eq_one_of_forall_char fun f => by
    rw [map_mul, map_inv, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← a.pull_comp h0, h f,
      mul_inv_cancel]
  rw [e, MonoidHom.comp_apply, MonoidHom.comp_apply, mul_inv_eq_one.1 key]
end GlobalTheory.TwistPull
