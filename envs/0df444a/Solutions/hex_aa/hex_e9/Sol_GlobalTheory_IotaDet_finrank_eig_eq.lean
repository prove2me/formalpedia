-- Prove2me | solution 1 for GlobalTheory.IotaDet.finrank_eig_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:24:38.420609+00:00
-- url     : https://prove2.me/submissions/d7f9ead3-02b8-4a08-a813-ad605f4ebf90

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_c8.hex_cf.Thm_GlobalTheory_IotaDet_charpoly_action_eq_pow
import Theorems.hex_64.hex_28.Thm_GlobalTheory_IotaDet_exists_generator
import Theorems.hex_7e.hex_02.Thm_GlobalTheory_IotaDet_eigen_all
import Theorems.hex_78.hex_a6.Thm_GlobalTheory_IotaDet_padic_injective
import Theorems.hex_2e.hex_ac.Thm_GlobalTheory_IotaDet_minpoly_separable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ]
      [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N →
      ∀ (ρT : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) ℤ_[p]) (τ : Λ →+* O),
      (∀ c : ℤ_[p], τ (algebraMap ℤ_[p] Λ c) = GlobalTheory.Sandwich.padicToO p O c) →
      Module.finrank C (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.eig C (fun a => (ρT a).map (GlobalTheory.Sandwich.padicToO p O)) τ) = N := by
  intro p _ C _ _ _ v O _ _ _ _ hv Λ _ _ _ _ _ _ N h hh ρ τ hτ
  classical
  obtain ⟨a, ha, hdeg⟩ := exists_generator p Λ
  have hch := charpoly_action_eq_pow p Λ a hdeg N h hh ρ
  letI : Algebra ℤ_[p] C := ((algebraMap O C).comp (padicToO p O)).toAlgebra
  let t : Λ →ₐ[ℤ_[p]] C := { (algebraMap O C).comp τ with
    commutes' := fun c => congrArg (algebraMap O C) (hτ c) }
  let R : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) C := (Algebra.ofId ℤ_[p] C).mapMatrix.comp ρ
  have hsep := minpoly_separable (algebraMap ℤ_[p] C) a
  set f := (minpoly ℤ_[p] a).map (algebraMap ℤ_[p] C) with hf
  have hroot : f.IsRoot (t a) := by
    rw [Polynomial.IsRoot, hf, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  have he : eig C (fun a => (ρ a).map (padicToO p O)) τ =
      Module.End.eigenspace (Matrix.toLin' (R a)) (t a) := by
    ext w
    simp only [eig, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    exact ⟨fun H => H a, fun H b => eigen_all (padic_injective _) a ha R t w H b⟩
  have hz : Polynomial.aeval (R a) f = 0 := by
    rw [hf, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hz' : Polynomial.aeval (Matrix.toLin' (R a)) f = 0 := by
    have h3 := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := C) (n := Fin h)) (R a) f
    rw [hz, map_zero] at h3
    exact h3
  have hss := Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hz'
  have hcp : (R a).charpoly = f ^ N := by
    rw [hf, ← Polynomial.map_pow, ← hch, ← Matrix.charpoly_map]; rfl
  rw [he, ← hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hcp, ← Polynomial.count_roots,
    Polynomial.roots_pow, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem (Polynomial.nodup_roots hsep)
      ((Polynomial.mem_roots hsep.ne_zero).2 hroot), mul_one]
end GlobalTheory.IotaDet
