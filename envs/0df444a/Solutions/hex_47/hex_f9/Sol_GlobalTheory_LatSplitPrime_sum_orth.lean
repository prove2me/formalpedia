-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.sum_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:21:06.245355+00:00
-- url     : https://prove2.me/submissions/f571d351-414d-461b-8df6-6479981e9f48

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution {O M ι : Type} [CommRing O] [AddCommGroup M] [Module O M] {σ : O →+* O}
    (h : M →ₗ[O] M →ₛₗ[σ] O) [Fintype ι] (c : ι → O) (w : ι → M) (ho : ∀ i j, i ≠ j → h (w i) (w j) = 0) :
    h (∑ i, c i • w i) (∑ i, c i • w i) = ∑ i, c i * σ (c i) * h (w i) (w i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [ho i j hi, mul_zero]) (by simp)]
  ring
end GlobalTheory.LatSplitPrime
