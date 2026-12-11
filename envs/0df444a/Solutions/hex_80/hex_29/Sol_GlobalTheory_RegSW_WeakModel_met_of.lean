-- Prove2me | solution 1 for GlobalTheory.RegSW.WeakModel.met_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:17:26.352283+00:00
-- url     : https://prove2.me/submissions/0c8d0fd4-57f2-4e0e-a41b-2c857a82b8fe

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FirstTermWeak
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ConclusionZero
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_3f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalSumAndHyperbolicSumSpaces
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_6e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsPairResThetaInt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_64.hex_8d.Thm_GlobalTheory_Core_Rk_IP_FockModel_hyp
import Theorems.hex_d6.hex_12.Thm_GlobalTheory_Core_Rk_IP_Model_isSplit_two
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_Core_Rk_IP_isKFinVec_of_isFockVec
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_Core_Rk_IwAd_hasIw_Kmax
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_61.hex_2a.Thm_GlobalTheory_Doubling_isCompact_Khat
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_OrthSumSp_hypSp_sigOK
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_OrthSumSp_posSp_sigOK
import Theorems.hex_73.hex_94.Thm_GlobalTheory_WeilExist_exists_isWeilDatumO
import Theorems.hex_09.hex_8a.Thm_GlobalTheory_WeilParts_exists_isEtaTilde_unramified
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.OrthSumSp (posSp hypSp hypSumDec posSp_sigOK hypSp_sigOK)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW GlobalTheory.RegSW.WeakModel
variable {D : D7}
namespace GlobalTheory.RegSW.WeakModel
theorem _root_.solution (h : FirstTermWeak) (A T T' : HSp D) (t : ℕ) (d : HypDec T T' t) (hA : HSpace.SigOK A) (hT : HSpace.SigOK T)
    (hr : T.rank + T'.rank = 2 * A.rank) (hlt : T'.rank < T.rank) (h0 : 0 < T'.rank)
    (hc : IsAniso T' ∨ ∃ (T₀ : HSp D) (r' : ℕ) (_ : HypDec T' T₀ r'), IsAniso T₀ ∧ 0 < r') : Met A T T' := by
  obtain ⟨ψ, χ, ω, a, θ, sS, sT, ν, 𝓕, -, φ, hω, ha, hθ, hS, hsT, hK, hν, -, hφ, h1⟩ :=
    GlobalTheory.Core.Rk.IP.FockModel.hyp A T hA hT (by omega) (by omega)
  obtain ⟨η, hη⟩ := GlobalTheory.WeilParts.exists_isEtaTilde_unramified D
  obtain ⟨ω', hω'⟩ := GlobalTheory.WeilExist.exists_isWeilDatumO D ψ hω.std (dblSp A) T' 1 χ ⟨η, hη⟩ hω.hecS hω.hecT hω.resS
    (resEta_parity hω.resT (by omega))
  obtain ⟨b, hb⟩ := exists_isMaj T
  obtain ⟨b', hb'⟩ := exists_isMaj T'
  have h2 := fun v => GlobalTheory.Core.Rk.IP.Model.isSplit_two (D := D) v
  obtain ⟨Ψ, B, p1, p2, p3, p4⟩ := h D ψ A T T' t d hr hlt h0 χ ω ω' hω hω' a b ha hb (GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D A a ha)
    (GlobalTheory.Core.Rk.IwAd.hasIw_Kmax D T T' t d b h2 hb) ν 𝓕 hν Measure.haar inferInstance θ hθ sS sT hS hsT hK
    (hc.imp_right fun ⟨T₀, r', d₀, e1, e2⟩ => ⟨T₀, r', d₀, b', e1, e2, hb', GlobalTheory.Core.Rk.IwAd.hasIw_Kmax D T' T₀ r' d₀ b' h2 hb'⟩)
    φ hφ (GlobalTheory.Core.Rk.IP.isKFinVec_of_isFockVec D ψ θ _ T 1 χ ω sS sT hω hθ hS hsT _ (isCompact_Khat A a) hK φ hφ)
  exact ⟨ψ, χ, ω, ω', a, ν, 𝓕, Measure.haar, φ, hω, hω', inferInstance, hν, h1, Ψ, B, p1, p2, p3, p4⟩
end GlobalTheory.RegSW.WeakModel
