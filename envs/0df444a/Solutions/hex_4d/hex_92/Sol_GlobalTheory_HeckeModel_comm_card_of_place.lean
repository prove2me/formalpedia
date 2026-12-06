-- Prove2me | solution 1 for GlobalTheory.HeckeModel.comm_card_of_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:19.388214+00:00
-- url     : https://prove2.me/submissions/52907901-23d7-4abe-8ff2-36995d3234bd

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_3c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMultMapRightTranslateFiniteAdelicNormalizerStatement
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_95.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfCharsStatement
import Definitions.hex_c9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomainStatement
import Definitions.hex_cb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomainStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModelStatement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Theorems.hex_d8.hex_28.Thm_GlobalTheory_HeckeModel_mem_of_isDC
import Theorems.hex_4c.hex_57.Thm_GlobalTheory_T_exists_anti_involution_of_chars
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Bridge Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HeckeModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem solution {P : HeightOneSpectrum (𝓞 D.host.E)} {e : Formalism.L2.Theta.AE D} (he : IsIdemAt e P)
    {K large₂ : Subgroup (GA D V)} (hLg : ∀ g, g ∈ large₂ ↔ SuppAt e V g) (hK : ∀ g, g ∈ K ↔ g ∈ locPart V (KsphC V ∅) e)
    {x y : GA D V} (hx : x ∈ large₂) (hy : y ∈ large₂) {A B A' : Finset (GA D V)} (hA : IsDC K x A) (hB : IsDC K y B)
    (hA' : IsDC K x⁻¹ A') {F : GA D V → ℂ} (hF : ∀ k ∈ K, ∀ h, F (h * k) = F h) :
    heckeLin V A (heckeLin V B F) = heckeLin V B (heckeLin V A F) ∧ A.card = A'.card := by
  have hle : K ≤ large₂ := fun g hg => (hLg g).2 ((hK g).1 hg).2
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := (GlobalTheory.T.involution_spherical_hecke_anti V P e he).1
  refine GlobalTheory.T.exists_anti_involution_of_chars K large₂ 1 x y A B A' F
    (fun k hk => ⟨k, hk, 1, K.one_mem, hle hk, (mul_one k).symm, fun l _ => Commute.one_left l⟩) (fun _ _ => rfl)
    ⟨τ, fun g hg => (hLg _).2 (t1 g ((hLg g).1 hg)), fun a ha b hb => t2 a b ((hLg _).1 ha) ((hLg _).1 hb),
      fun a ha => t3 a ((hLg _).1 ha), fun k hk => (hK _).2 ⟨t4 k ((hK k).1 hk.1), t1 k ((hLg k).1 hk.2)⟩, fun g hg => ?_⟩
    (mem_of_isDC hle hx hA) (mem_of_isDC hle hy hB) (mem_of_isDC hle (large₂.inv_mem hx) hA') hA hB hA'
    (fun k h => by simpa using hF k k.2 h)
  obtain ⟨a, ha, b, hb, h⟩ := t5 g ((hLg g).1 hg)
  exact ⟨a, ⟨(hK a).2 ha, (hLg a).2 ha.2⟩, b, ⟨(hK b).2 hb, (hLg b).2 hb.2⟩, h⟩
