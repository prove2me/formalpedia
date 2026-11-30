-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SRL.srLift_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:11:03.515645+00:00
-- url     : https://prove2.me/submissions/f9d0aa19-31f5-498f-b070-166e988fa6db

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
import Theorems.hex_c5.hex_68.Thm_Formalism_L2_SG_Pf_SRL_exists_local
import Theorems.hex_e6.hex_84.Thm_Formalism_L2_SG_Pf_SRL_exists_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.SRL
theorem _root_.solution (hfin : {m : Ideal R | m.IsMaximal}.Finite) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (K : Submodule R (Fin (n + 1) → R)) (hA : ∀ i, A i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (hK : ∀ v, ∃ x, v - A *ᵥ x ∈ K) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) R, (∀ j, (fun i => H i j) ∈ K) ∧ (∀ i, H i (Fin.last n) = 0) ∧
      IsUnit (A + H).det := by
  classical
  let S := hfin.toFinset
  have hSm : ∀ m ∈ S, m.IsMaximal := fun m hm => hfin.mem_toFinset.1 hm
  have hloc : ∀ m ∈ S, ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) R, (∀ j, (fun i => G i j) ∈ K) ∧
      (∀ i, G i (Fin.last n) = 0) ∧ (A + G).det ∉ m := fun m hm => by
    haveI := hSm m hm
    exact exists_local m A K hA hK
  choose! G hGK hGl hGd using hloc
  have hidem : ∀ m ∈ S, ∃ e : R, e - 1 ∈ m ∧ ∀ m' ∈ S, m' ≠ m → e ∈ m' :=
    fun m hm => exists_idem S hSm m hm
  choose! e he1 he0 using hidem
  refine ⟨∑ m ∈ S, e m • G m, fun j => ?_, fun i => ?_, ?_⟩
  · have hc : (fun i => (∑ m ∈ S, e m • G m) i j) = ∑ m ∈ S, e m • fun i => G m i j := by
      funext i
      simp [Matrix.sum_apply, Finset.sum_apply]
    rw [hc]
    exact K.sum_mem fun m hm => K.smul_mem _ (hGK m hm j)
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun m hm => by rw [Matrix.smul_apply, hGl m hm i, smul_zero]
  · by_contra hu
    obtain ⟨M, hM, hdetM⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
    have hMS : M ∈ S := hfin.mem_toFinset.2 hM
    apply hGd M hMS
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hdetM ⊢
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at hdetM ⊢
    convert hdetM using 2
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    congr 1
    rw [Matrix.sum_apply, map_sum, Finset.sum_eq_single M]
    · have h1 : Ideal.Quotient.mk M (e M) = 1 := by
        rw [← map_one (Ideal.Quotient.mk M)]
        exact Ideal.Quotient.eq.2 (he1 M hMS)
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, h1, one_mul]
    · intro b hb hbM
      rw [Matrix.smul_apply, smul_eq_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 (he0 b hb M hMS (Ne.symm hbM)), zero_mul]
    · intro h
      exact absurd hMS h
end Formalism.L2.SG.Pf.SRL
