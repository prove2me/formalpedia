-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdSndTheta.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:48:23.870822+00:00
-- url     : https://prove2.me/submissions/376d38a2-c8ad-4c44-acbd-763c17398bb0

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Theorems.hex_cc.hex_d9.Thm_GlobalTheory_CompanionTheory_StdSndTheta_exists_den_dualCoord
import Theorems.hex_83.hex_ba.Thm_GlobalTheory_CompanionTheory_StdSndTheta_exists_mul_dualCoord
import Theorems.hex_34.hex_9f.Thm_GlobalTheory_CompanionTheory_StdSndTheta_stdSnd_isSB
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_16.hex_40.Thm_GlobalTheory_PlaceDatum_exists_isThetaAt
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_13.hex_d5.Thm_GlobalTheory_PlaceModelSum_placeModelExistsSum
import Theorems.hex_0f.hex_14.Thm_GlobalTheory_PlaceVec_exists_isThetaAt
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_06.hex_74.Thm_GlobalTheory_PlaceVec_infPart_cA
import Theorems.hex_c3.hex_28.Thm_GlobalTheory_SchrTheta_isTheta_placeModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdSndTheta
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.CompanionTheory.StdSndTheta
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A' WW : HSp D) (rA' : Rig A') (rW : Rig WW) (ν : (AE D)ˣ →* Circle) (e : AE D) (S : Finset (Pl D.host.E)) (I : Ideal (𝓞 D.host.E)) (a : ℕ) (vac : WO A' WW → ℂ), rA'.Is → rW.Is → IsHeckeChar D ν → IsIdemSum e S → I ≠ ⊥ → IsVacO ψ θ A' WW rA'.s rW.s rA'.Λ rW.Λ vac → ∃ f, IsThetaAt ψ (symplO A' WW) (heisO ψ A' WW) (cA D e) (latO A' WW rA'.Λ rW.Λ fun _ => True) 1 vac (stdSnd ν e I a A' WW rA'.β rW.β) f ∧ IsThetaFunO ψ A' WW f := by
  intro D ψ θ A' WW rA' rW ν e S I a vac hA hW hν he hI hv
  have hee := GlobalTheory.PlaceVec.idemSum_mul_self he
  have ha : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, hee]
  have hinf := GlobalTheory.PlaceVec.infPart_cA (GlobalTheory.PlaceVec.idemSum_infPart he)
  have hSd : IsSelfDualC A' rA'.Λ := hA.1
  have hSB : IsSBHalf (cA D e) (latO A' WW rA'.Λ rW.Λ fun _ => True) (stdSnd ν e I a A' WW rA'.β rW.β) :=
    stdSnd_isSB hν.1 he hI a A' WW rA'.β rW.β _ (exists_den_dualCoord hSd.1.fg hW.1.1.fg rA'.β rW.β)
      (exists_mul_dualCoord hSd.1 hW.1.1 hinf rA'.β rW.β)
  obtain ⟨Tm, hTm⟩ := (GlobalTheory.PlaceModelSum.placeModelExistsSum D ψ hv.1 A' WW rA'.Λ rW.Λ hSd hW.1 _ e he vac hv.2.theta
    hv.2.lat).2
  obtain ⟨f, h⟩ := GlobalTheory.PlaceVec.exists_isThetaAt hv.1 hSd hW.1 ha hinf ⟨Tm, hTm⟩ hSB
  refine ⟨f, h, ?_⟩
  rw [h.2 Tm hTm]
  exact GlobalTheory.SchrTheta.isTheta_placeModel D ψ hv.1 A' WW rA'.Λ rW.Λ hSd hW.1 (cA D e) ha hinf vac hv.2.theta Tm hTm _ hSB
end GlobalTheory.CompanionTheory.StdSndTheta
