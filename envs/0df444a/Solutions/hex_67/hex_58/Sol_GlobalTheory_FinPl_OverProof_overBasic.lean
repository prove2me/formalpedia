-- Prove2me | solution 1 for GlobalTheory.FinPl.OverProof.overBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:49:10.786874+00:00
-- url     : https://prove2.me/submissions/81f0f4cc-9983-49c5-94ad-29f6f3a43155

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_ad.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSplitHalfLatticeCoordinatesIntegralStatement
import Definitions.hex_45.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulMemHomLatticeOfIntegralFrameCoordsStatement
import Definitions.hex_9d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixUniformlyLocallyConstantBounStatement
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplecticPairingLatticeAwaySupportedAtPlaceEqZeStatement
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeIndicatorOnSplitHalfEqHalfIndicatorStatement
import Definitions.hex_7f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorHomSelfDualComponentsSchwartzBruhatStatement
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Theorems.hex_27.hex_80.Thm_GlobalTheory_FinPl_OverProof_isSBHalf_extFun
import Theorems.hex_06.hex_76.Thm_GlobalTheory_FinPl_OverProof_symplO_off_eq_zero
import Theorems.hex_67.hex_5a.Thm_GlobalTheory_FinPl_OverProof_extFun_latInd
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_FinPl_OverProof_latInd_mem_SB
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_FinPl_OverProof_dualPair
import Theorems.hex_4a.hex_d9.Thm_GlobalTheory_FinPl_OverProof_isLatVac_zero
import Theorems.hex_a0.hex_48.Thm_GlobalTheory_FinPl_OverProof_isLatVac_add
import Theorems.hex_83.hex_08.Thm_GlobalTheory_FinPl_OverProof_isLatVac_smul
import Theorems.hex_4b.hex_89.Thm_GlobalTheory_FinPl_OverProof_isLatVac_heis
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_f9.hex_ae.Thm_GlobalTheory_FinPl_OffSympl_symplO_off_eq_zero
import Theorems.hex_18.hex_20.Thm_GlobalTheory_LatPair_latInd_mem_SB
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_66.hex_62.Thm_GlobalTheory_PlaceDatum_placeModel_unique_of_dual
import Theorems.hex_93.hex_27.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_half
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_PlaceModel_exists_placeModel
import Theorems.hex_4d.hex_60.Thm_GlobalTheory_PlaceModel_infPart_half
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_5f.hex_f9.Thm_GlobalTheory_SchrTheta_isTheta_heis_fin
import Theorems.hex_f1.hex_6a.Thm_GlobalTheory_SchrTheta_placeModel_induction
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_WeilVacMove_isTheta_add
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_0e.hex_3b.Thm_GlobalTheory_WeilVacMove_isTheta_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OverProof
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SchrTheta
variable {D : D7}
namespace GlobalTheory.FinPl.OverProof
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.OverBasic D := by
  intro D k _ _ _ _ p n n' _ _ _ _ ψ hψ S T α β LS LT hS hT f₀ hvac
  obtain ⟨ε, hε, heq⟩ := p.above
  have hs := p.split
  have he := hs.1
  have hec := hs.2.1
  have he' : cA D p.e * cA D p.e = cA D p.e := by rw [← map_mul, he]
  have hs' : IsSplitIdem D (cA D p.e) :=
    ⟨he', by rw [cA_cA, mul_comm, hec], p.v, ε, hε, by rw [cA_cA, add_comm, heq]⟩
  have heε : algebraMap (AF D.host.F) (AE D) ε * p.e = p.e := by rw [← heq]; linear_combination he + hec
  have heε' : algebraMap (AF D.host.F) (AE D) ε * cA D p.e = cA D p.e := by rw [← heq]; linear_combination he' + hec
  obtain ⟨hLL', hX, hY, hfin, hden⟩ := dualPair hψ hS hT hs hε heq
  set Λ := latO S T (LS : Set _) (LT : Set _) (· = p.v) with hΛ
  have hex : ∃ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) p.e Λ 1 f₀ Tm :=
    exists_placeModel ψ hec Λ hLL' hX hY hfin one_ne_zero f₀
      (fun u hu => hvac.2.2 p.e hs u hu.1 ((isHalf_iff S T).2 hu.2))
      (fun u hu => hvac.2.2 _ hs' u hu.1 ((isHalf_iff S T).2 hu.2))
  obtain ⟨Tm, hTm⟩ := hex
  have huniq := fun {T₁ T₂} (h₁ : IsPlaceModel ψ (symplO S T) (heisO ψ S T) p.e Λ 1 f₀ T₁)
      (h₂ : IsPlaceModel ψ (symplO S T) (heisO ψ S T) p.e Λ 1 f₀ T₂) {Φ} (hΦ : IsSBHalf p.e Λ Φ) =>
    placeModel_unique_of_dual ψ Λ hLL' hX hfin hden h₁ h₂ hΦ
  have hfX : ∀ x ∈ half S T p.e, ∀ i j, (p.e + cA D p.e) * x i j = x i j := fun x hx i j => by
    have h1 := (isHalf_iff S T).2 hx i j
    linear_combination (1 - cA D p.e) * h1 + x i j * hec
  have hfY : ∀ y ∈ half S T (cA D p.e), ∀ i j, (p.e + cA D p.e) * y i j = y i j := fun y hy i j => by
    have h1 := (isHalf_iff S T).2 hy i j
    linear_combination (1 - p.e) * h1 + y i j * hec
  refine ⟨fun Ψ hΨ => ?_, fun Ψ f hf => ?_, fun hU ΛS ΛT hLS hLT => ?_⟩
  · have hΦ := isSBHalf_extFun D k p n n' S T α β LS LT hS hT Ψ hΨ
    refine ⟨Tm (extFun α β Ψ), ⟨hS, hT, hvac, hΨ, ⟨Tm, hTm⟩, fun T' hT' => huniq hTm hT' hΦ⟩, fun f hf => ?_⟩
    exact hf.2.2.2.2.2 Tm hTm
  · have hΦ := isSBHalf_extFun D k p n n' S T α β LS LT hS hT Ψ hf.2.2.2.1
    have hfe : f = Tm (extFun α β Ψ) := hf.2.2.2.2.2 Tm hTm
    rw [hfe]
    refine ⟨placeModel_induction ψ Λ hLL' hX hfin hden hTm (IsThetaFunO ψ S T) GlobalTheory.WeilVacMove.isTheta_zero
      (fun _ _ => GlobalTheory.WeilVacMove.isTheta_add) (fun c _ => GlobalTheory.WeilVacMove.isTheta_smul c)
      (fun x hx g hg => isTheta_heis_fin hψ hg (infPart_half hε heε hx))
      (fun y hy g hg => isTheta_heis_fin hψ hg (infPart_half hε heε' hy))
      hvac.1 hΦ, fun MS MT P hP hv => ⟨?_, ?_⟩⟩
    · exact placeModel_induction ψ Λ hLL' hX hfin hden hTm (IsThetaFunO ψ S T) GlobalTheory.WeilVacMove.isTheta_zero
        (fun _ _ => GlobalTheory.WeilVacMove.isTheta_add) (fun c _ => GlobalTheory.WeilVacMove.isTheta_smul c)
        (fun x hx g hg => isTheta_heis_fin hψ hg (infPart_half hε heε hx))
        (fun y hy g hg => isTheta_heis_fin hψ hg (infPart_half hε heε' hy))
        hvac.1 hΦ
    · have hv2 : IsLatVac (heisO ψ S T) (latO S T (MS : Set (Fin S.rank → D.host.E)) (MT : Set (Fin T.rank → D.host.E)) P) f₀ := hv.2
      exact placeModel_induction ψ Λ hLL' hX hfin hden hTm
        (IsLatVac (heisO ψ S T) (latO S T (MS : Set (Fin S.rank → D.host.E)) (MT : Set (Fin T.rank → D.host.E)) P)) (isLatVac_zero ψ S T _)
        (fun _ _ => isLatVac_add) (fun c _ => isLatVac_smul c)
        (fun x hx g hg => isLatVac_heis (fun u hu => symplO_off_eq_zero D k p S T _ _ P hP u hu x (hfX x hx)) hg)
        (fun y hy g hg => isLatVac_heis (fun u hu => symplO_off_eq_zero D k p S T _ _ P hP u hu y (hfY y hy)) hg)
        hv2 hΦ
  · have hE := extFun_latInd D k p n n' S T α β LS LT hS hT hU ΛS ΛT hLS hLT
    refine ⟨hS, hT, hvac, latInd_mem_SB D k p n n' S T α β LS LT hS hT ΛS ΛT hLS hLT, ⟨Tm, hTm⟩, fun T' hT' => ?_⟩
    have := hT'.vac
    rw [one_smul] at this
    change f₀ = T' (extFun α β (latInd ΛS ΛT))
    rw [hE, this]
end GlobalTheory.FinPl.OverProof
