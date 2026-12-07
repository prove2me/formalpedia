-- Prove2me | solution 1 for GlobalTheory.LeviTorusH.dot_yx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:53:23.304779+00:00
-- url     : https://prove2.me/submissions/a123f794-8581-411c-afab-1f0b9001bff2

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
import Theorems.hex_dd.hex_23.Thm_GlobalTheory_LeviTorusH_conj_mulVec
import Theorems.hex_06.hex_7b.Thm_GlobalTheory_LeviTorusH_conj_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviTorusH
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {X Y : Fin n → R}
  (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j)
  (hXY : X ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 1)
include hc hJ hXY
namespace GlobalTheory.LeviTorusH
theorem _root_.solution : Y ⬝ᵥ J *ᵥ (fun i => c (X i)) = 1 := by
  rw [dotProduct_mulVec]
  rw [← conj_mulVec c J hJ Y hc, ← conj_dot, dotProduct_comm (J *ᵥ _) X, hXY, map_one]
end GlobalTheory.LeviTorusH
