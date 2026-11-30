-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:42.734982+00:00
-- url     : https://prove2.me/submissions/ebe83b1d-5f93-4286-896b-b7d5ef9cebac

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
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {σ : O →+* O} (h : M →ₗ[O] M →ₛₗ[σ] O)
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution {k : ℕ} (v : Fin k → M) (m : Fin k → O) (n : O) (hn : σ n = n)
    (ho : ∀ i j, i ≠ j → h (v i) (v j) = 0) (hm : ∀ i, m i * h (v i) (v i) = n) :
    ∃ π : M →ₗ[O] M, (∀ x, π x = n • x - ∑ i, (m i * h x (v i)) • v i) ∧ (∀ x, π x ∈ perp h v) ∧
      (∀ x ∈ perp h v, π x = n • x) ∧ ∀ x ∈ perp h v, ∀ y, h x (π y) = n * h x y := by
  let π : M →ₗ[O] M := n • LinearMap.id - ∑ i, (m i • h.flip (v i)).smulRight (v i)
  have e : ∀ x, π x = n • x - ∑ i, (m i * h x (v i)) • v i := fun x => by
    simp [π, LinearMap.sum_apply]
  refine ⟨π, e, fun x j => ?_, fun x hx => ?_, fun x hx y => ?_⟩
  · rw [e]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [ho i j hi, mul_zero]) (by simp), ← hm j]
    ring
  · rw [e, Finset.sum_eq_zero fun i _ => by rw [hx i, mul_zero, zero_smul], sub_zero]
  · rw [e, map_sub, map_sum, Finset.sum_eq_zero fun i _ => by rw [map_smulₛₗ, hx i, smul_zero], sub_zero,
      map_smulₛₗ, hn, smul_eq_mul]
end GlobalTheory.LatSplitPrime
