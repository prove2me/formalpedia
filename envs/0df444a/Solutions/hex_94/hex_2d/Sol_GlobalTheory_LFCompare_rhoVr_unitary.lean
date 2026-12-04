-- Prove2me | solution 1 for GlobalTheory.LFCompare.rhoVr_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:42:55.387815+00:00
-- url     : https://prove2.me/submissions/f2e553df-8224-4892-9abb-38c7da43861f

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIoLFRecIff
import Theorems.hex_e1.hex_9f.Thm_GlobalTheory_LFCompare_det_norm_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open GlobalTheory GlobalTheory.LFCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K) (lam : ι → DomWeight n)
namespace GlobalTheory.LFCompare
theorem _root_.solution (γ : Matrix (Fin n) (Fin n) E) (h : γᴴ * γ = 1) (v : VV K lam) :
    ((rhoVr emb lam (uGL γ h) v : VV K lam) : Pol K ι n) =
      (∏ τ, emb τ γ.det ^ (-(lam τ).detShift)) • Formalism.GradedWeylDivisibility.blockAct K (fun τ => γᴴ.map (emb τ)) (v : Pol K ι n) := by
  change detTwK lam (invTrK (embGL emb (uGL γ h))) • trAct (invTrK (embGL emb (uGL γ h))) (v : Pol K ι n) = _
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [detPow, Units.val_zpow_eq_zpow_val, zpow_neg, ← inv_zpow]
  congr 1
  change (γᴴ.map (emb τ))ᵀ.det = _
  rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_conjTranspose, ← map_inv₀,
    eq_inv_of_mul_eq_one_left (det_norm_one h)]
end GlobalTheory.LFCompare
