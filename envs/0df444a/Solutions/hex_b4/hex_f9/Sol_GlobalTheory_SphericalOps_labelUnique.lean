-- Prove2me | solution 1 for GlobalTheory.SphericalOps.labelUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:15:59.630631+00:00
-- url     : https://prove2.me/submissions/e63f57bb-adb2-47cd-b1e8-9580fbc2de36

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabelStatement
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisorStatement
import Definitions.hex_c3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlaceStatement
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_SphericalOps_exists_loc
import Theorems.hex_c4.hex_df.Thm_GlobalTheory_SphericalOps_isDC_of_rep
import Theorems.hex_b6.hex_09.Thm_GlobalTheory_SphericalOps_split_triv
import Theorems.hex_2e.hex_72.Thm_GlobalTheory_SphericalOps_local_data
import Theorems.hex_08.hex_27.Thm_GlobalTheory_SphericalOps_inv_loc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_HkB_dcOp_eq_and_level
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalOps
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
open Formalism.IndefR.Bridge
variable {J L : Subgroup (GA D V)} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}
variable {χ : GA D V → ℂ}
variable {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
namespace GlobalTheory.SphericalOps
theorem _root_.solution (hu : ∀ P : HeightOneSpectrum (𝓞 D.host.E), RealUnif P) :
    LabelUnique (J : Set (GA D V)) χ Sb := by
  rintro P d R R' ⟨e, f, ϖ, α, -, hP, h1, h2, hd, hJ, hχ, hα, hD, hR, hc⟩
    ⟨e', f', ϖ', α', -, hP', h1', h2', -, -, -, hα', hD', hR', hc'⟩ F hF
  obtain ⟨rfl, rfl⟩ := ((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 P e f hP).2.2.2.1 e' f' hP'
  obtain ⟨L, hL⟩ := exists_loc (V := V) hP
  exact (GlobalTheory.HkB.dcOp_eq_and_level (J ⊓ L) L 1 α α' R R' F split_triv (fun _ _ => rfl)
    (fun a ha => (hL _).2 (hR a ha)) (fun a ha => (hL _).2 (hR' a ha)) (isDC_of_rep hL hc) (isDC_of_rep hL hc')
    ((local_data (hu P) hP hL hJ).2.2 ϖ ϖ' d α α' h1 h2 h1' h2' hd hα hα' hD hD') (inv_loc hL hχ hF)).1
end GlobalTheory.SphericalOps
