-- Prove2me | solution 1 for GlobalTheory.TwU.WildChar.readsK_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:41.603489+00:00
-- url     : https://prove2.me/submissions/4d0bcb1d-802a-4381-b5f9-3958cfa738bc

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_81.hex_51.Thm_GlobalTheory_TwU_WildChar_detAt_mid
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.WildChar
open _root_.Formalism.L2.Col _root_.Formalism.L2.DIV _root_.Formalism.L2.Ker _root_.Formalism.UG _root_.Formalism.L2.Forms
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
namespace GlobalTheory.TwU.WildChar
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m)
    {bad : Set (HeightOneSpectrum (𝓞 B.host.F))} {Ch : Type} (chOf : (I.stp u a i).Cl → Ch) (K : Fam I l Z u a i hi bad chOf)
    {P : HeightOneSpectrum (𝓞 B.host.E)} (hP : P ∈ I.Q a) {η : (P.adicCompletion B.host.E)ˣ →* ℂˣ}
    (hη : ∀ y : (P.adicCompletion B.host.E)ˣ, (∃ e : B.host.E, (y : P.adicCompletion B.host.E) = algebraMap B.host.E _ e) → η y = 1)
    (h : I.ReadsK l Z u a i hi chOf K) : I.ReadsK l Z u a i hi chOf fun β => twistChart (D := I.rec7 l Z) (K β) P η := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, { hk with chr := fun c x κ h1 h2 => ?_ }⟩
  have e3 : detAt B.host.F (B.R.N i) P η x.1 = 1 := detAt_mid hP (I.Q_subset_SQ a hP) hη h2 (hk.pt c)
  refine Eq.trans ?_ (hk.chr c x κ h1 h2)
  show (((K (chOf c)).lev.chi x * detAt B.host.F (B.R.N i) P η x.1 : ℂˣ) : ℂ) = _
  rw [e3, mul_one]
  rfl
end GlobalTheory.TwU.WildChar
