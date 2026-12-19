-- Prove2me | solution 1 for OppenheimRelay.charlie_leftover_qubits
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:07:40.259654+00:00
-- url     : https://prove2.me/submissions/b6f0082b-5147-4694-baff-9197f9d6fa34

import Mathlib
import Definitions.hex_13.hex_52.Def_QAlgorithms_Papers_Independent_Gap48_P20
import Definitions.hex_4b.hex_fb.Def_OppenheimRelay_miA_RB
import Definitions.hex_16.hex_47.Def_OppenheimRelay_miA_RC
import Definitions.hex_40.hex_99.Def_OppenheimRelay_miA_C
import Definitions.hex_71.hex_ee.Def_OppenheimRelay_miA_B

open QAlgorithms QAlgorithms.Papers.Independent.Gap48.P20
open OppenheimRelay

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RelaySpectrum
attribute [local instance] Classical.decEq
variable {K F X : Type*} [Fintype K] [Fintype F] [Fintype X]

def g (z : ℂ) : ℝ := z.re * Real.logb 2 z.re

lemma spectral (M : Matrix K K ℂ) (h : M.IsHermitian) :
    vnEntropy M = -((M.charpoly.roots.map g).sum) := by
  let V : Matrix K K ℂ := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh (f : ℝ → ℝ) : cfc f M =
      V * diagonal (fun i => (f (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum,
    h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map,Function.comp_def,g,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re]
  rfl

lemma gram (M : Matrix K F ℂ) :
    vnEntropy (M * Mᴴ) = vnEntropy (Mᵀ * Mᵀᴴ) := by
  have he : (Mᵀ * Mᵀᴴ).charpoly = (Mᴴ * M).charpoly := by
    rw [← charpoly_transpose (Mᴴ * M),transpose_mul]
    rfl
  rw [spectral _ (isHermitian_mul_conjTranspose_self _),
    spectral _ (isHermitian_mul_conjTranspose_self _),he]
  have h := charpoly_mul_comm' M Mᴴ
  have r := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (charpoly_monic _).ne_zero),Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero _ Polynomial.X_ne_zero) (charpoly_monic _).ne_zero)] at r
  have e := congrArg (fun a : Multiset ℂ => (a.map g).sum) r
  have hz : g 0 = 0 := by simp [g]
  have zeros (n : ℕ) : ((n • ({0} : Multiset ℂ)).map g).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [hz]
  simpa [zeros] using e

lemma marginal (ψ : EuclideanSpace ℂ X) (e : X ≃ K × F) :
    redistributionMarginal (pureDensity ψ) (fun i => (e i).1) (fun i => (e i).2) =
      let M : Matrix K F ℂ := Matrix.of fun a b => ψ (e.symm (a,b))
      M * Mᴴ := by
  ext a b
  simp only [redistributionMarginal,← e.symm.sum_comp,Fintype.sum_prod_type,
    e.apply_symm_apply,pureDensity,Matrix.of_apply,mul_apply,conjTranspose_apply]
  simp [ite_and,← starRingEnd_apply]

lemma complementary (ψ : EuclideanSpace ℂ X) (e : X ≃ K × F) :
    subsystemEntropy (pureDensity ψ) (fun i => (e i).1) (fun i => (e i).2) =
    subsystemEntropy (pureDensity ψ) (fun i => (e i).2) (fun i => (e i).1) := by
  unfold subsystemEntropy
  rw [marginal ψ e]
  have h := marginal ψ (e.trans (Equiv.prodComm K F))
  change redistributionMarginal (pureDensity ψ) (fun i => (e i).2) (fun i => (e i).1) = _ at h
  rw [h]
  exact gram (Matrix.of fun a b => ψ (e.symm (a,b)))
end RelaySpectrum

theorem solution {A C B R : Type*} [Fintype A] [Nonempty A]
    [Fintype C] [Nonempty C] [Fintype B] [Nonempty B] [Fintype R] [Nonempty R]
    (psi : EuclideanSpace ℂ (RelaySource A C B R)) (hpsi : IsState psi) :
    miA_RB psi / 2 - (miA_RC psi / 2 - miA_C psi / 2) = miA_B psi / 2 := by
  let e : RelaySource A C B R ≃ (A × B) × (R × C) :=
    ⟨fun ⟨r,a,c,b⟩ => ((a,b),r,c), fun ⟨⟨a,b⟩,r,c⟩ => (r,a,c,b), fun _ => rfl, fun _ => rfl⟩
  let f : RelaySource A C B R ≃ (R × B) × (A × C) :=
    ⟨fun ⟨r,a,c,b⟩ => ((r,b),a,c), fun ⟨⟨r,b⟩,a,c⟩ => (r,a,c,b), fun _ => rfl, fun _ => rfl⟩
  let g : RelaySource A C B R ≃ (R × A × B) × C :=
    ⟨fun ⟨r,a,c,b⟩ => ((r,a,b),c), fun ⟨⟨r,a,b⟩,c⟩ => (r,a,c,b), fun _ => rfl, fun _ => rfl⟩
  let h : RelaySource A C B R ≃ (R × A × C) × B :=
    ⟨fun ⟨r,a,c,b⟩ => ((r,a,c),b), fun ⟨⟨r,a,c⟩,b⟩ => (r,a,c,b), fun _ => rfl, fun _ => rfl⟩
  have he := RelaySpectrum.complementary psi e
  have hf := RelaySpectrum.complementary psi f
  have hg := RelaySpectrum.complementary psi g
  have hh := RelaySpectrum.complementary psi h
  dsimp only [e,f,g,h,Equiv.coe_fn_mk] at he hf hg hh
  unfold miA_RB miA_RC miA_C miA_B
  rw [he,hf,hg,hh]
  ring

end
