-- Prove2me | solution 1 for CrystallineSemistableComparison.D.mkPowers_dK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:55:38.528313+00:00
-- url     : https://prove2.me/submissions/9a8c2612-b0ce-4943-8988-466a1c2137a3

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_6e.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ExactUpToSpan
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable {R : Type} [CommRing R] {p : ℕ}
variable {T : Type u'} [Category.{v'} T] (j : T ⥤ PfC p R)
variable (A : PfC p R) (B : Type) [CommRing B] [Algebra R B] [Algebra A.obj B] [IsScalarTower R A.obj B] (hB : Pf p B)
  (K : ℕ → Type) [∀ n, CommRing (K n)] [∀ n, Algebra R (K n)] [∀ n, Algebra A.obj (K n)] [∀ n, IsScalarTower R A.obj (K n)]
  (hK : ∀ n, Pf p (K n)) (ι : ∀ n, Fin n → (B →ₐ[A.obj] K n)) (hι : ∀ n, IsWP (ι n))
  (δ : ∀ n, Fin (n + 1) → (K n →ₐ[A.obj] K (n + 1)))
  (hδ : ∀ n k i, (δ n k).comp (ι n i) = ι (n + 1) (k.succAbove i))
  (hrel : ∀ (n : ℕ) (k : Fin (n + 2)) (i : Fin (n + 1)),
    (δ (n + 1) (k.succAbove i)).comp (δ n (i.predAbove k)) = (δ (n + 1) k).comp (δ n i))
  (h0 : Function.Bijective (algebraMap A.obj (K 0))) (h1 : Function.Bijective (ι 1 0))
namespace CrystallineSemistableComparison.D
theorem _root_.solution (N : Type) [AddCommGroup N] [Module R N] (n : ℕ) (w : N ⊗[R] K n) :
    (mkPowers j A B hB K hK ι hι δ hδ hrel h0 h1).dK j (tensF p R N) n w = ((alt (δ n)).restrictScalars R).lTensor N w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul a b =>
    rw [Powers.dK, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, alt, LinearMap.sum_apply,
      LinearMap.sum_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    exact (map_zsmul (TensorProduct.mk R N (K (n + 1)) a) _ _).symm
end CrystallineSemistableComparison.D
