-- Prove2me | solution 1 for GlobalTheory.BigOn.exists_core_coreTies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:06.184494+00:00
-- url     : https://prove2.me/submissions/93283a2c-6c8e-43f7-a7b6-9a0024a005d6

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoreJOfChiOKNoVol
import Definitions.hex_86.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotIsUnitNatCastPrimeRingOfIntegers
import Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
import Definitions.hex_18.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoreTiesOfHyp
import Theorems.hex_63.hex_2f.Thm_GlobalTheory_BigOn_coreTies_of_is
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_40.Thm_Formalism_IndefR_FWT_algTie_algTop
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_23.Thm_GlobalTheory_FinalJoin2_exists_coreJ_of_chiOK_noVol
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.RealIndexBound GlobalTheory.BigOn.Inhab
open GlobalTheory GlobalTheory.BigOn
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.BigOn
theorem _root_.solution (D : D7) (L : SizeData₂ D) (EX : ErrX D) (C : Formalism.L2.Host.CharFrame D)
    (h₁ : FieldOK0 D D.host.pde) (h₂ : FieldOK0 D D.host.pde') (hs : FieldSmall D L)
    (hE : ∀ k, barE D (EX.piG k) ∈ (C.P.pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)))
    (hd : ∀ x, ((C.del.1 x : ℂˣ) : ℂ) ∈ FO D) (hd' : ∀ x, ((C.del'.1 x : ℂˣ) : ℂ) ∈ FO D)
    (chi₀ : ℕ → (Formalism.L2.Theta.AE D)ˣ →* Circle) (hchi : ChiOK D chi₀) :
    ∃ J : CoreJ D, LawsJ J ∧ LawsCore J.toCore ∧ J.Q.Canon ∧ (∀ j, 1 ≤ (J.Q.Dw j).p + (J.Q.Dw j).q) ∧ HalfEX J.toCore EX ∧
      J.pb = C.P.pb ∧ (∀ j, J.chiW j J.σ₀ = chi₀ j) ∧ (∃ a : Algebra J.Q.c.F D.what₂.LL, @AlgTie D J a) ∧ IsParametersCompatibleWithCharFrame L EX J C := by
  obtain ⟨J, hJ, hc, hcan, hpb, hr, hχ⟩ := exists_coreJ_of_chiOK_noVol D h₁.full h₁.zetaM C.P.pb C.P.pb_over chi₀ hchi
  have hH : HalfEX J.toCore EX := fun i => by
    show barE D (EX.piG i) ∈ (J.pb i).asIdeal.map _
    rw [hpb]
    exact hE i
  refine ⟨J, hJ, hc, hcan, hr, hH, hpb, hχ, ⟨_, algTie_algTop J hJ.pins.2.2.1⟩, ?_⟩
  rintro _ G _ _ Pl0 T0 A R μ0 rfl hL
  exact ⟨coreTies_of_is hL hpb hc hcan hr hH h₁ h₂ hs hd hd', fun mu S =>
    coreTies_of_is (R := { R with mu := mu, twPl := S }) hL hpb hc hcan hr hH h₁ h₂ hs hd hd'⟩
end GlobalTheory.BigOn
