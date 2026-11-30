-- Prove2me | solution 1 for GlobalTheory.LocAzumaya.exists_den_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:16.465885+00:00
-- url     : https://prove2.me/submissions/d8648089-5146-4655-977f-71a95fd5b018

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_dd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAll
import Theorems.hex_d7.hex_5c.Thm_GlobalTheory_SepModel_exists_nat_integral
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier



set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood Module
open GlobalTheory GlobalTheory.LocAzumaya
namespace GlobalTheory.LocAzumaya
theorem _root_.solution : ∀ (F B : Type) [Field F] [NumberField F] [Ring B] [Algebra F B] (Λ : Subring B),
    Module.Finite ℤ Λ → ∀ (ι : Type) [Fintype ι] (e : Module.Basis ι F B),
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ Λ, ∀ k, IsIntegral ℤ ((D : F) * e.repr x k) := by
  intro F B _ _ _ _ Λ hfin ι _ e
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := Λ)
  obtain ⟨D, hD, hDi⟩ := GlobalTheory.SepModel.exists_nat_integral
    (Finset.univ.image fun p : Fin n × ι => e.repr (s p.1 : B) p.2)
  refine ⟨D, hD, fun x hx => ?_⟩
  have key : ∀ y : Λ, y ∈ Submodule.span ℤ (Set.range s) →
      ∀ k, IsIntegral ℤ ((D : F) * e.repr (y : B) k) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      intro k
      exact hDi _ (Finset.mem_image.2 ⟨(j, k), Finset.mem_univ _, rfl⟩)
    | zero => intro k; simpa using isIntegral_zero
    | add y z _ _ hy hz =>
      intro k
      simpa [mul_add] using (hy k).add (hz k)
    | smul a y _ hy =>
      intro k
      have : (D : F) * e.repr ((a • y : Λ) : B) k = (a : F) * ((D : F) * e.repr (y : B) k) := by
        have hc : ((a • y : Λ) : B) = (a : F) • (y : B) := by
          have h0 : ((a • y : Λ) : B) = a • (y : B) := rfl
          rw [h0, zsmul_eq_mul, Algebra.smul_def, map_intCast]
        rw [hc]
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        ring
      rw [this]
      have ha : IsIntegral ℤ (a : F) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F a))
      exact ha.mul (hy k)
  intro k
  exact key ⟨x, hx⟩ (by rw [hs]; trivial) k
end GlobalTheory.LocAzumaya
