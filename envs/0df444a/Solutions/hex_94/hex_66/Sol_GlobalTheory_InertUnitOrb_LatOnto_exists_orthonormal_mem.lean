-- Prove2me | solution 1 for GlobalTheory.InertUnitOrb.LatOnto.exists_orthonormal_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:29:25.342542+00:00
-- url     : https://prove2.me/submissions/5f0688f4-a1df-4db0-b130-7e10dd0893b0

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfNormNeZero
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
import Definitions.hex_b0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeStandardHermitian
import Theorems.hex_1b.hex_48.Thm_GlobalTheory_InvolutionTraceUnit_clear_denominator
import Theorems.hex_e8.hex_ca.Thm_GlobalTheory_InvolutionTraceUnit_exists_unit_length
import Theorems.hex_0b.hex_cd.Thm_GlobalTheory_InvolutionTraceUnit_norm_unit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
section Lattice
variable {O E V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
theorem extend_family [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [FiniteDimensional E V] (c : E →+* E) (s : O →+* O) (hs : ∀ x, s (s x) = x)
    (hcs : ∀ x, c (algebraMap O E x) = algebraMap O E (s x)) (θ : O)
    (hθ : θ - s θ ∉ maximalIdeal O) (h : V → V → E)
    (ha : ∀ y y' z, h (y + y') z = h y z + h y' z) (hm : ∀ (a : E) y z, h (a • y) z = a * h y z)
    (hc : ∀ y z, h z y = c (h y z)) (L : Submodule O V) (hfg : L.FG)
    (hspan : Submodule.span E (L : Set V) = ⊤)
    (hdual : ∀ y, y ∈ L ↔ ∀ z ∈ L, h y z ∈ (algebraMap O E).range)
    (k : ℕ) (hk : k < Module.finrank E V) (v : Fin k → V) (hv : ∀ i, v i ∈ L)
    (hon : ∀ i j, h (v i) (v j) = if i = j then 1 else 0) :
    ∃ e ∈ L, h e e = 1 ∧ ∀ i, h e (v i) = 0 := by
  classical
  have inj := IsFractionRing.injective O E
  let B : V → V →ₗ[E] E := fun z =>
    { toFun := fun y => h y z, map_add' := fun y y' => ha y y' z,
      map_smul' := fun a y => hm a y z }
  have hB : ∀ z y, B z y = h y z := fun _ _ => rfl
  let φ : V →ₗ[E] (Fin k → E) := LinearMap.pi fun i => B (v i)
  have hφ : ∀ y, y ∈ LinearMap.ker φ ↔ ∀ i, h y (v i) = 0 := by
    intro y
    rw [LinearMap.mem_ker, funext_iff]
    rfl
  let L' : Submodule O V := L ⊓ (LinearMap.ker φ).restrictScalars O
  have hL' : ∀ y, y ∈ L' ↔ y ∈ L ∧ y ∈ LinearMap.ker φ := fun y => Iff.rfl
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨y₀, hy₀, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨d, hd, hdy⟩ := clear_denominator (E := E) L y₀ (by rw [hspan]; trivial)
  have hne : L' ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨d • y₀, (hL' _).2 ⟨hdy, ?_⟩, ?_⟩
    · rw [← algebraMap_smul E d]; exact Submodule.smul_mem _ _ hy₀
    · rw [← algebraMap_smul E d]; exact smul_ne_zero (by simpa using hd) hy0
  obtain ⟨e, he, u, hu, hue⟩ := exists_unit_length c s hs hcs θ hθ h ha hm hc (LinearMap.ker φ) L'
    (hfg.of_le inf_le_left) hne (fun y hy => hy.2)
    (fun y hy z hz => (hdual y).1 hy.1 z hz.1)
    (by
      intro y hy hyz
      refine (hL' y).2 ⟨(hdual y).2 fun z hz => ?_, hy⟩
      have hz' : z - ∑ i, h z (v i) • v i ∈ L' := by
        refine (hL' _).2 ⟨sub_mem hz (Submodule.sum_mem _ fun i _ => ?_), (hφ _).2 fun j => ?_⟩
        · obtain ⟨a, hai⟩ := (hdual z).1 hz (v i) (hv i)
          rw [← hai, algebraMap_smul]
          exact L.smul_mem _ (hv i)
        · rw [← hB, map_sub, map_sum]
          simp only [hB, hm, hon]
          simp
      have := hyz _ hz'
      have hvy : ∀ i, h (v i) y = 0 := fun i => by rw [hc, (hφ y).1 hy i, map_zero]
      rw [hc, ← hB, map_sub, map_sum] at this
      simp only [hB, hm, hvy, mul_zero, Finset.sum_const_zero, sub_zero] at this
      rw [hc]
      exact this)
  have hsu : s u = u := inj (by rw [← hcs, hue, ← hc])
  obtain ⟨w, hw⟩ := norm_unit s hs θ hθ u hu hsu
  have hwu : IsUnit w := isUnit_of_mul_isUnit_left (hw ▸ hu)
  obtain ⟨r, hr⟩ := hwu.exists_right_inv
  have hr' : s w * s r = 1 := by rw [← map_mul, hr, map_one]
  have key : r * (s r * u) = 1 := by
    linear_combination (-(r * s r)) * hw + (s w * s r) * hr + hr'
  refine ⟨r • e, L.smul_mem _ he.1, ?_, fun i => ?_⟩
  · rw [← algebraMap_smul E r, hm, hc, hm, map_mul, ← hc, hcs, ← hue, ← map_mul, ← map_mul, key,
      map_one]
  · rw [← algebraMap_smul E r, hm, (hφ e).1 he.2 i, mul_zero]
end Lattice
end GlobalTheory.InvolutionTraceUnit
end
section
namespace GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
theorem exists_orthonormal {K : GlobalTheory.UnitLemma.UQ} (n : ℕ) (V : Type) [AddCommGroup V] [Module K.E V]
    [Module K.O V] [IsScalarTower K.O K.E V] [FiniteDimensional K.E V] (h : V → V → K.E)
    (ha : ∀ y y' z, h (y + y') z = h y z + h y' z) (hm : ∀ (a : K.E) y z, h (a • y) z = a * h y z)
    (hc : ∀ y z, h z y = K.c (h y z)) (hn : Module.finrank K.E V = n) (L : Submodule K.O V)
    (hfg : L.FG) (hspan : Submodule.span K.E (L : Set V) = ⊤)
    (hdual : ∀ y, y ∈ L ↔ ∀ z ∈ L, h y z ∈ (algebraMap K.O K.E).range) :
    ∃ v : Fin n → V, (∀ i, v i ∈ L) ∧ ∀ i j, h (v i) (v j) = if i = j then 1 else 0 := by
  have inj := IsFractionRing.injective K.O K.E
  choose f hf using K.c_int
  let s : K.O →+* K.O :=
    { toFun := f
      map_one' := inj (by rw [← hf]; simp)
      map_mul' := fun x y => inj (by simp [← hf])
      map_zero' := inj (by rw [← hf]; simp)
      map_add' := fun x y => inj (by simp [← hf]) }
  have hcs : ∀ x, (K.c : K.E →+* K.E) (algebraMap K.O K.E x) = algebraMap K.O K.E (s x) := hf
  have hs : ∀ x, s (s x) = x := fun x => inj (by rw [← hcs, ← hcs]; exact K.c_c _)
  obtain ⟨θ, θ', hθ', hθ⟩ := K.c_res
  obtain rfl : θ' = s θ := inj (by rw [← hθ', ← hcs]; rfl)
  have main : ∀ k ≤ n, ∃ v : Fin k → V, (∀ i, v i ∈ L) ∧
      ∀ i j, h (v i) (v j) = if i = j then 1 else 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv, hon⟩ := ih (by omega)
      obtain ⟨e, he, he1, he0⟩ := extend_family (K.c : K.E →+* K.E) s hs hcs θ hθ h ha hm hc L hfg
        hspan hdual k (by omega) v hv hon
      refine ⟨Fin.cons e v, fun i => ?_, fun i j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using he
        · simpa using hv i
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simpa using he1
        · simpa [(Fin.succ_ne_zero j).symm] using he0 j
        · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, if_false]
          rw [hc, he0, map_zero]
        · simpa using hon i j
  exact main n le_rfl
end GlobalTheory.InvolutionTraceUnit
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb
noncomputable section
open GlobalTheory GlobalTheory.InertUnitOrb GlobalTheory.InertUnitOrb.LatOnto
open GlobalTheory.InertUnitOrb.ModelOfN
theorem solution {K : UQ} (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module K.E V] [Module K.O V]
    [IsScalarTower K.O K.E V] [FiniteDimensional K.E V] (h : V → V → K.E),
    (∀ y y' z, h (y + y') z = h y z + h y' z) → (∀ (a : K.E) y z, h (a • y) z = a * h y z) →
    (∀ y z, h z y = K.c (h y z)) → Module.finrank K.E V = n → ∀ L : Submodule K.O V, L.FG →
    Submodule.span K.E (L : Set V) = ⊤ → (∀ y, y ∈ L ↔ ∀ z ∈ L, h y z ∈ (algebraMap K.O K.E).range) →
    ∃ v : Fin n → V, (∀ i, v i ∈ L) ∧ ∀ i j, h (v i) (v j) = if i = j then 1 else 0 := by
  first
  | exact @_root_.GlobalTheory.InvolutionTraceUnit.exists_orthonormal
  | exact _root_.GlobalTheory.InvolutionTraceUnit.exists_orthonormal
  | (apply _root_.GlobalTheory.InvolutionTraceUnit.exists_orthonormal <;> assumption)
  | (intros; apply _root_.GlobalTheory.InvolutionTraceUnit.exists_orthonormal <;> assumption)
  | (intros; apply @_root_.GlobalTheory.InvolutionTraceUnit.exists_orthonormal <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.InvolutionTraceUnit.exists_orthonormal ..)
