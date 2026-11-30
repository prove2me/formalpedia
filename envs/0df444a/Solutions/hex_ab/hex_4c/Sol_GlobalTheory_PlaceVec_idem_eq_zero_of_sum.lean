-- Prove2me | solution 1 for GlobalTheory.PlaceVec.idem_eq_zero_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:25.485701+00:00
-- url     : https://prove2.me/submissions/84b984ea-1d0f-4961-bfbc-903db9883dc4

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_9d.hex_35.Thm_GlobalTheory_PlaceVec_eq_zero_of_mul_idem_sum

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
namespace GlobalTheory.PlaceVec
theorem _root_.solution {A ι : Type} [CommRing A] (tf : ∀ (n : ℕ) (z : A), 0 < n → n * z = 0 → z = 0)
    (p : ι → A) (s : Finset ι) (hp : ∀ i ∈ s, p i * p i = p i) (h : ∑ i ∈ s, p i = 0) : ∀ i ∈ s, p i = 0 := by
  intro i hi
  classical
  rw [← Finset.add_sum_erase s p hi] at h
  refine eq_zero_of_mul_idem_sum tf p (s.erase i) (fun j hj => hp j (Finset.mem_of_mem_erase hj)) 1 _ one_pos ?_
  push_cast
  linear_combination (p i) * h - hp i hi
end GlobalTheory.PlaceVec
