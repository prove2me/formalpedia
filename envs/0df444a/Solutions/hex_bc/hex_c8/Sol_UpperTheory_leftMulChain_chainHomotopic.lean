-- Prove2me | solution 1 for UpperTheory.leftMulChain_chainHomotopic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:03.109467+00:00
-- url     : https://prove2.me/submissions/e80837ed-0b4a-49d2-9c35-db74974e6f50

import Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
import Definitions.hex_41.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LeftMulChainChainHomotopic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.ZK UpperTheory.V.ZK.PM
section
variable (A : Type) [CommRing A] {G : Type} [Group G]
private theorem lmul_single (h : G) (m : ℕ) (x : Fin m → G) (a : A) :
    lmul A h m (Finsupp.single x a) = Finsupp.single (fun i => h * x i) a := by
  simp [lmul]
private theorem lmul_cone (h a : G) (m : ℕ) (y : Ch A G m) :
    lmul A h (m + 1) (cone A a m y) = cone A (h * a) m (lmul A h m y) := by
  simp only [lmul, cone, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext x i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
private theorem lmul_rmul (h k : G) (m : ℕ) (y : Ch A G m) :
    lmul A h m (rmul A k m y) = rmul A k m (lmul A h m y) := by
  simp only [lmul, rmul, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext x i
  simp [mul_assoc]
private theorem pr_lmul (h : G) (m : ℕ) (y : Ch A G (m + 1)) :
    pr A G m (lmul A h (m + 1) y) = pr A G m y := by
  simp only [lmul, pr, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext x i
  simp [mul_assoc]
private theorem lmul_hp (h k : G) : ∀ (m : ℕ) (y : Ch A G m),
    lmul A h (m + 1) (hp A k m y) = hp A k m (lmul A h m y)
  | 0, y => by simp [hp]
  | m + 1, y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single x a =>
      rw [lmul_single]
      simp only [hp, Finsupp.linearCombination_single, map_smul]
      rw [lmul_cone, map_sub, lmul_rmul, lmul_hp h k m, lmul_single, lmul_single]
      rfl
private theorem lmul_hd (h k k' : G) : ∀ (m : ℕ) (y : Ch A G m),
    lmul A h (m + 2) (hd A k k' m y) = hd A k k' m (lmul A h m y)
  | 0, y => by simp [hd]
  | m + 1, y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single x a =>
      rw [lmul_single]
      simp only [hd, Finsupp.linearCombination_single, map_smul]
      rw [lmul_cone, map_add, lmul_hp, lmul_rmul, lmul_hd h k k' m, lmul_single, lmul_single]
      rfl
end
end

set_option autoImplicit false
open UpperTheory.V.ZK UpperTheory.V.ZK.PM
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] (G : Type) [Group G] (k k' h : G) (m : ℕ) (z : Ch A G (m + 1)), pr A G (m + 2) (hd A k k' (m + 1) (lmul A h (m + 1) z)) = pr A G (m + 2) (hd A k k' (m + 1) z) := by
  intro A _ G _ k k' h m z
  rw [← lmul_hd]
  exact pr_lmul A h (m + 2) _
end UpperTheory
