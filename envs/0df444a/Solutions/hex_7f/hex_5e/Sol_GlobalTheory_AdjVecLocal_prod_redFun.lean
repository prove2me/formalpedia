-- Prove2me | solution 1 for GlobalTheory.AdjVecLocal.prod_redFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:23:15.384938+00:00
-- url     : https://prove2.me/submissions/0283fdc4-3b69-4f0b-895c-7498a174ddc1

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
import Theorems.hex_1c.hex_d2.Thm_GlobalTheory_AdjVecLocal_frMapAdj_smul
import Theorems.hex_4d.hex_a8.Thm_GlobalTheory_AdjVecLocal_frMapAdj_half
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdjVecLocal
variable {D : D7}
variable (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
open Classical
namespace GlobalTheory.AdjVecLocal
theorem _root_.solution (s : Finset (Formalism.L2.DIV.Pl D.host.E)) (es : Formalism.L2.DIV.Pl D.host.E → AE D)
    (hes : ∀ PP ∈ s, Formalism.L2.NTheta.IsIdemAt (es PP) PP)
    (ω : ∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP) → ℂ) (x : WO S T)
    (hx : IsHalf (cA D (∑ PP ∈ s, es PP)) x) :
    ∏ PP ∈ s, redFun S T βS βT (cA D (es PP)) PP (ω PP) (cA D (es PP) • x) =
      if IsIntM (frMapAdj S T βS βT x) then ∏ PP ∈ s, ω PP (redM PP (frMapAdj S T βS βT x)) else 0 := by
  split_ifs with hi
  · refine Finset.prod_congr rfl fun PP hPP => ?_
    obtain ⟨h1, h2⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D _ _ (hes PP hPP)
    have h3 : IsIntM (toEAf D (es PP) • frMapAdj S T βS βT x) := fun i j => mul_mem h1 (hi i j)
    have h4 : IsHalf (cA D (es PP)) (cA D (es PP) • x) := fun i j => by
      change cA D (es PP) * (cA D (es PP) * x i j) = cA D (es PP) * x i j
      rw [← mul_assoc, ← RingHom.map_mul, (hes PP hPP).1.1]
    unfold redFun
    rw [frMapAdj_smul, if_pos ⟨h4, h3⟩]
    refine congrArg (ω PP) (Matrix.ext fun i j => ?_)
    refine (dif_pos (h3 i j)).trans (Eq.trans ?_ (dif_pos (hi i j)).symm)
    have := (Formalism.L2.DIV.resS D.host.F PP).map_mul ⟨_, h1⟩ ⟨_, hi i j⟩
    rw [h2, one_mul] at this
    exact this
  · have : ∃ PP ∈ s, ¬ IsIntM (toEAf D (es PP) • frMapAdj S T βS βT x) := by
      by_contra h
      push_neg at h
      refine hi fun i j => ?_
      rw [← frMapAdj_half S T βS βT hx i j, map_sum, Finset.sum_mul]
      exact sum_mem fun PP hPP => h PP hPP i j
    obtain ⟨PP, hPP, h⟩ := this
    refine Finset.prod_eq_zero hPP ?_
    unfold redFun
    rw [frMapAdj_smul, if_neg fun h' => h h'.2]
end GlobalTheory.AdjVecLocal
