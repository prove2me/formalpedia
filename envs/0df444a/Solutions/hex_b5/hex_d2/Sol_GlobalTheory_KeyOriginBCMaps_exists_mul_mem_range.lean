-- Prove2me | solution 1 for GlobalTheory.KeyOriginBCMaps.exists_mul_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:06.809421+00:00
-- url     : https://prove2.me/submissions/d9e37b40-1b68-4095-985a-fdb0b032525e

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosureBaseChangeMapsAndRetraction
import Theorems.hex_63.hex_ac.Thm_GlobalTheory_KeyOriginBCMaps_phi_tmul
import Theorems.hex_7b.hex_1c.Thm_GlobalTheory_KeyOriginBCMaps_algebraMap_L
import Theorems.hex_f1.hex_ca.Thm_GlobalTheory_KeyOriginBCMaps_bc_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
namespace GlobalTheory.KeyOriginBCMaps
theorem _root_.solution (hf : Function.Injective f)
    (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) (x : S ⊗[R₁] BC β DA) :
    ∃ m ∈ den A₁ R₁ S, x * algebraMap S (S ⊗[R₁] BC β DA) m ∈ (phi hRS hβ hD).range := by
  have hrange : ∀ s : S, algebraMap S (S ⊗[R₁] BC β DA) s ∈ (phi hRS hβ hD).range :=
    fun s => (phi hRS hβ hD).range.algebraMap_mem s
  have hadd : ∀ x y : S ⊗[R₁] BC β DA,
      (∃ m ∈ den A₁ R₁ S, x * algebraMap S (S ⊗[R₁] BC β DA) m ∈ (phi hRS hβ hD).range) →
      (∃ m ∈ den A₁ R₁ S, y * algebraMap S (S ⊗[R₁] BC β DA) m ∈ (phi hRS hβ hD).range) →
      (∃ m ∈ den A₁ R₁ S, (x + y) * algebraMap S (S ⊗[R₁] BC β DA) m ∈ (phi hRS hβ hD).range) := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, mul_mem hm hn, ?_⟩
    have e : (x + y) * algebraMap S (S ⊗[R₁] BC β DA) (m * n) =
        (x * algebraMap S _ m) * algebraMap S _ n + (y * algebraMap S _ n) * algebraMap S _ m := by
      rw [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem hx (hrange n)) (mul_mem hy (hrange m))
  have hzero : ∃ m ∈ den A₁ R₁ S, (0 : S ⊗[R₁] BC β DA) * algebraMap S _ m ∈ (phi hRS hβ hD).range :=
    ⟨1, one_mem _, by rw [zero_mul]; exact zero_mem _⟩
  have hkey : ∀ (g : Over β) (d : DA), ∃ m ∈ den A₁ R₁ S,
      (1 : S) ⊗ₜ[R₁] (g ⊗ₜ[GenFib A R] d) * algebraMap S (S ⊗[R₁] BC β DA) m ∈
        (phi hRS hβ hD).range := by
    intro g d
    obtain ⟨⟨r₁, _, a₁, ha₁, rfl⟩, hg⟩ := IsLocalization.surj
      (Algebra.algebraMapSubmonoid R₁ (nonZeroDivisors A₁)) (show GenFib A₁ R₁ from g)
    obtain ⟨a, ha, hd⟩ := exists_mul_mem_closure A R DA d
    refine ⟨algebraMap R₁ S (algebraMap A₁ R₁ (a₁ * f a)),
      ⟨a₁ * f a, mul_mem ha₁ (fa_mem hf ha), rfl⟩,
      ⟨algebraMap R₁ S r₁ ⊗ₜ[R] (⟨_, hd⟩ : closure A R DA), ?_⟩⟩
    show phi hRS hβ hD _ = _
    rw [phi_tmul]
    have hl : algebraMap R₁ S r₁ ⊗ₜ[R₁] inclD β DA (baseHom A R DA (algebraMap A R a) * d) =
        algebraMap S (S ⊗[R₁] BC β DA) (algebraMap R₁ S r₁) *
          ((1 : S) ⊗ₜ[R₁] ((1 : Over β) ⊗ₜ[GenFib A R] (baseHom A R DA (algebraMap A R a) * d))) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
    have e2 : (1 : S) ⊗ₜ[R₁] (g ⊗ₜ[GenFib A R] d) *
        algebraMap S (S ⊗[R₁] BC β DA) (algebraMap R₁ S (algebraMap A₁ R₁ (a₁ * f a))) =
        (1 : S) ⊗ₜ[R₁] ((g ⊗ₜ[GenFib A R] d) *
          ((show Over β from algebraMap R₁ (GenFib A₁ R₁) (algebraMap A₁ R₁ (a₁ * f a))) ⊗ₜ[GenFib A R]
            (1 : DA))) := by
      rw [algebraMap_L hD, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e3 : algebraMap S (S ⊗[R₁] BC β DA) (algebraMap R₁ S r₁) *
          ((1 : S) ⊗ₜ[R₁] ((1 : Over β) ⊗ₜ[GenFib A R] (baseHom A R DA (algebraMap A R a) * d))) =
        (1 : S) ⊗ₜ[R₁] (((show Over β from algebraMap R₁ (GenFib A₁ R₁) r₁) ⊗ₜ[GenFib A R] (1 : DA)) *
          ((1 : Over β) ⊗ₜ[GenFib A R] (baseHom A R DA (algebraMap A R a) * d))) := by
      rw [algebraMap_L hD, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hl, e3, e2, bc_key hκ hβ g d r₁ a₁ a hg]
  have hD1 : ∀ y : BC β DA, ∃ m ∈ den A₁ R₁ S,
      (1 : S) ⊗ₜ[R₁] y * algebraMap S (S ⊗[R₁] BC β DA) m ∈ (phi hRS hβ hD).range := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simpa only [TensorProduct.tmul_zero] using hzero
    | tmul g d => exact hkey g d
    | add y z hy hz => rw [TensorProduct.tmul_add]; exact hadd _ _ hy hz
  induction x using TensorProduct.induction_on with
  | zero => exact hzero
  | tmul s y =>
    obtain ⟨m, hm, h⟩ := hD1 y
    refine ⟨m, hm, ?_⟩
    have e : s ⊗ₜ[R₁] y * algebraMap S (S ⊗[R₁] BC β DA) m =
        algebraMap S _ s * ((1 : S) ⊗ₜ[R₁] y * algebraMap S _ m) := by
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]
    exact mul_mem (hrange s) h
  | add x y hx hy => exact hadd _ _ hx hy
end GlobalTheory.KeyOriginBCMaps
