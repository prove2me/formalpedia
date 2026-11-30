-- Prove2me | solution 1 for GlobalTheory.PlaceVec.splitIdem_eq_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:10.351493+00:00
-- url     : https://prove2.me/submissions/25b4f1b3-36e7-4f50-bec4-14399bc4b110

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.PlaceVec
open GlobalTheory.PlaceModel GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.PlaceVec
theorem _root_.solution {a b : AE D} (ha : IsSplitIdem D a) (hb : IsSplitIdem D b) (hab : a * cA D b = 0)
    (hba : b * cA D a = 0) : a = b ∨ a * b = 0 := by
  obtain ⟨h1, h2, v, ε, ⟨α, rfl, ha1, ha0⟩, h3⟩ := ha
  obtain ⟨h1', h2', v', ε', ⟨α', rfl, hb1, hb0⟩, h3'⟩ := hb
  by_cases hv : v = v'
  · left
    subst hv
    have : α = α' := by
      refine RestrictedProduct.ext _ _ fun w => ?_
      change evalV D.host.F w α = evalV D.host.F w α'
      by_cases hw : w = v
      · rw [hw, ha1, hb1]
      · rw [ha0 w hw, hb0 w hw]
    subst this
    have h4 : a + cA D a = b + cA D b := h3.trans h3'.symm
    linear_combination (a + b) * h4 - h1 - h2 + hab - hba + h1' + h2'
  · right
    have : α * α' = 0 := by
      refine RestrictedProduct.ext _ _ fun w => ?_
      change evalV D.host.F w (α * α') = evalV D.host.F w 0
      rw [map_mul, map_zero]
      by_cases hw : w = v
      · rw [hb0 w (hw ▸ hv), mul_zero]
      · rw [ha0 w hw, zero_mul]
    have h5 : pairA D.host.F 0 α * pairA D.host.F 0 α' = 0 := Prod.ext (mul_zero _) this
    have h4 : (a + cA D a) * (b + cA D b) = 0 := by rw [h3, h3', ← map_mul, h5, map_zero]
    have e1 : a = a * (a + cA D a) := by rw [mul_add, h1, h2, add_zero]
    have e2 : b = b * (b + cA D b) := by rw [mul_add, h1', h2', add_zero]
    rw [e1, e2, mul_mul_mul_comm, h4, mul_zero]
end GlobalTheory.PlaceVec
