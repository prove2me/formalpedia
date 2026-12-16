-- Prove2me | solution 1 for GlobalTheory.ThK.ZFinV.chains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:29.247483+00:00
-- url     : https://prove2.me/submissions/f2c690ac-4097-4e36-9df7-0d8d9d4776f7

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Definitions.hex_e1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaVanishing
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_95.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLieDerivativeInvariantStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialDatumStatement
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivativeStatement
import Definitions.hex_8f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftFiniteCenterSpan
import Theorems.hex_cb.hex_7f.Thm_GlobalTheory_ThK_ZFinV_det_ne_zero_of_isCartan
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_e8.hex_b8.Thm_GlobalTheory_RatDarboux_det_ne_zero_of_isCartan
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_ThK_Inhab_pairV
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_UnitaryVol_det_ne_zero_of_isCartan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinV
open GlobalTheory.ThK.FiniteLevelDerivatives GlobalTheory.ThetaFacInf GlobalTheory.ThetaFacInf.Fib
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ThK.ZFinV
theorem _root_.solution (hKP : GlobalTheory.ThK.KP) (hT : IsTriple B G X om om') : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ _), StrictMono N →
    (∀ i, GlobalTheory.Published.ThetaSubInf G.M B.ψ B.emb om (N i)) → m ≤ L := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hp := GlobalTheory.ThK.Inhab.pairV hT
  refine (hKP.howeDualityReal F E σ hT.base.cm a (a + a') G.V G.W G.M B.ψ X.β (X.β / X.α) om hT.base.std
    hT.geo.hV.herm (fun h0 => det_ne_zero_of_isCartan (hT.geo.hV.cartan w) ?_) hT.geo.hW.skew
    (fun h0 => det_ne_zero_of_isCartan (hT.geo.hW.cartan w) ?_) hp.resX hp.resW hp.hX hp.hW hT.weil B.emb hT.geo.hV.cartan
    hT.geo.hW.cartan).1
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · rw [Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, mul_zero]
end GlobalTheory.ThK.ZFinV
