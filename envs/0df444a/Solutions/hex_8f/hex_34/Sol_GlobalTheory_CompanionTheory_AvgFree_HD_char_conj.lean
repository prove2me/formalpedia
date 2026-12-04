-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.HD.char_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:11.784172+00:00
-- url     : https://prove2.me/submissions/3f6f9d08-2fa0-47d9-8eb4-c0b83d1ea83a

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_03.hex_b7.Thm_PI_IwaMeasEx_MH_char_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
variable [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
namespace GlobalTheory.CompanionTheory.AvgFree.HD
theorem _root_.solution (g : B →+* B) (hg : Continuous g) (hinv : ∀ x, g (g x) = x) (u : Bˣ) :
    addEquivAddHaarChar (mulE (Units.map (g : B →* B) u)) = addEquivAddHaarChar (mulE u) := by
  let e : B ≃ₜ+ B :=
    { toFun := g, invFun := g, left_inv := hinv, right_inv := hinv, map_add' := map_add g,
      continuous_toFun := hg, continuous_invFun := hg }
  have h2 : (e.symm.trans (mulE u)).trans e = mulE (Units.map (g : B →* B) u) := by
    ext x
    show g ((u : B) * g x) = g (u : B) * x
    rw [map_mul, hinv]
  rw [← h2]
  exact char_transport e (mulE u)
end GlobalTheory.CompanionTheory.AvgFree.HD
