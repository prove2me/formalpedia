-- Prove2me | solution 1 for GlobalTheory.ThetaStalk.exists_char_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:20:18.388036+00:00
-- url     : https://prove2.me/submissions/b0eb2b40-9540-4d0c-994d-4d95ff309ead

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_7a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsAlt
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
noncomputable section
open GlobalTheory GlobalTheory.ThetaStalk
theorem solution {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : AddChar G (Module.End ℂ V)) (g : V) (hg : g ≠ 0) (ht : ∀ u, ∃ N, 0 < N ∧ ρ (N • u) g = g) :
    ∃ (χ : AddChar G ℂ) (ℓ : V →ₗ[ℂ] ℂ), ℓ g ≠ 0 ∧ (∀ u, ρ u g = g → χ u = 1) ∧
      ∀ u f N, 0 < N → ρ (N • u) f = f → ℓ (ρ u f) = χ u * ℓ f := by
  classical
  let A := AddMonoidAlgebra ℂ G
  let π : A →ₐ[ℂ] Module.End ℂ V := AddMonoidAlgebra.lift ℂ (Module.End ℂ V) G ρ.toMonoidHom
  let x : G → A := fun u => AddMonoidAlgebra.single u 1
  have hπ : ∀ u, π (x u) = ρ u := fun u => by
    simp [π, x, A]
  have hx0 : x 0 = 1 := rfl
  have hxa : ∀ u w, x (u + w) = x u * x w := fun u w => by
    simp [x, A, AddMonoidAlgebra.single_mul_single]
  have hxn : ∀ (n : ℕ) u, x (n • u) = x u ^ n := fun n u => by
    simp [x, A, AddMonoidAlgebra.single_pow]
  let I : Ideal A :=
    { carrier := {a | π a g = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq] at *
        rw [smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero] }
  have hI : I ≠ ⊤ := fun h => hg (by
    have : π 1 g = 0 := (h.ge Submodule.mem_top : (1 : A) ∈ I)
    simpa using this)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have hfix : ∀ u, ρ u g = g → Ideal.Quotient.mk m (x u) = 1 := fun u hu => by
    rw [← map_one (Ideal.Quotient.mk m), Ideal.Quotient.eq]
    refine hIm ?_
    show π (x u - 1) g = 0
    rw [map_sub, map_one, hπ, LinearMap.sub_apply, hu, Module.End.one_apply, sub_self]
  have hint : Algebra.IsIntegral ℂ (A ⧸ m) := ⟨fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction a using AddMonoidAlgebra.induction_on with
    | of u =>
      obtain ⟨N, hN, h⟩ := ht u
      refine IsIntegral.of_pow hN ?_
      have := hfix _ h
      rw [hxn, map_pow] at this
      change IsIntegral ℂ (Ideal.Quotient.mk m (x u) ^ N)
      rw [this]
      exact isIntegral_one
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | smul r a ha => exact ha.smul r⟩
  let φ : ℂ ≃ₐ[ℂ] (A ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let c : A →ₐ[ℂ] ℂ := φ.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  have hc : ∀ a, π a g = 0 → c a = 0 := fun a ha => by
    have : Ideal.Quotient.mk m a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIm ha)
    show φ.symm (Ideal.Quotient.mk m a) = 0
    rw [this, map_zero]
  let χ : AddChar G ℂ :=
    { toFun := fun u => c (x u)
      map_zero_eq_one' := by rw [hx0, map_one]
      map_add_eq_mul' := fun u w => by rw [hxa, map_mul] }
  have hχ : ∀ u, ρ u g = g → χ u = 1 := fun u hu => by
    show φ.symm (Ideal.Quotient.mk m (x u)) = 1
    rw [hfix u hu, map_one]
  let S : Submodule ℂ V :=
    { carrier := {f | ∃ a, c a ≠ 0 ∧ π a f = 0}
      add_mem' := by
        rintro f f' ⟨a, ha, haf⟩ ⟨b, hb, hbf⟩
        refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero ha hb, ?_⟩
        have h1 : π (a * b) f = 0 := by rw [mul_comm, map_mul, Module.End.mul_apply, haf, map_zero]
        rw [map_add, h1, map_mul, Module.End.mul_apply, hbf, map_zero, add_zero]
      zero_mem' := ⟨1, by rw [map_one]; exact one_ne_zero, map_zero _⟩
      smul_mem' := by
        rintro r f ⟨a, ha, haf⟩
        exact ⟨a, ha, by rw [map_smul, haf, smul_zero]⟩ }
  have hgS : g ∉ S := by
    rintro ⟨a, ha, hag⟩
    exact ha (hc a hag)
  obtain ⟨ℓ, hℓ, hℓS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hgS inferInstance
  refine ⟨χ, ℓ, hℓ, hχ, fun u f N hN hf => ?_⟩
  obtain ⟨N₀, hN₀, h₀⟩ := ht u
  have hz : χ u ^ (N * N₀) = 1 := by
    rw [mul_comm, pow_mul, ← AddChar.map_nsmul_eq_pow, hχ _ h₀, one_pow]
  have hM : 0 < N * N₀ := Nat.mul_pos hN hN₀
  have hz0 : χ u ≠ 0 := fun h => by
    rw [h, zero_pow hM.ne'] at hz
    exact zero_ne_one hz
  have hxf : π (x u ^ (N * N₀)) f = f := by
    rw [pow_mul, ← hxn, map_pow, hπ, Module.End.pow_apply]
    exact Function.iterate_fixed hf _
  have hmem : ρ u f - χ u • f ∈ S := by
    refine ⟨∑ i ∈ Finset.range (N * N₀), x u ^ i * algebraMap ℂ A (χ u) ^ (N * N₀ - 1 - i), ?_, ?_⟩
    · have h1 : c (x u) = χ u := rfl
      simp only [map_sum, map_mul, map_pow, AlgHom.commutes, h1, Algebra.algebraMap_self, RingHom.id_apply]
      rw [geom_sum₂_self]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hM.ne') (pow_ne_zero _ hz0)
    · have h2 : ρ u f - χ u • f = π (x u - algebraMap ℂ A (χ u)) f := by
        rw [map_sub, hπ, AlgHom.commutes, LinearMap.sub_apply, Module.algebraMap_end_apply]
      rw [h2, ← Module.End.mul_apply, ← map_mul, geom_sum₂_mul, map_sub, LinearMap.sub_apply, hxf, ← map_pow, hz,
        map_one, map_one, Module.End.one_apply, sub_self]
  have h3 : ℓ (ρ u f - χ u • f) = 0 := by
    have := Submodule.mem_map_of_mem (f := ℓ) hmem
    rwa [hℓS, Submodule.mem_bot] at this
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
