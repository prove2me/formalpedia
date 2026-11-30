-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:41:29.746417+00:00
-- url     : https://prove2.me/submissions/9da4e68e-abfd-47bd-815b-507b6feffbf1

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution {n : ℕ} (v : Fin n → ℤ) (hv : v ≠ 0) (i0 : Fin n) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (m : ℤ), U * V = 1 ∧ V * U = 1 ∧ m ≠ 0 ∧
      v = m • fun i => U i i0 := by
  classical
  obtain ⟨k, snf⟩ := (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin n))
  have hvN : v ∈ Submodule.span ℤ {v} := Submodule.mem_span_singleton_self v
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exfalso
      subst hk
      apply hv
      have h0 : (⟨v, hvN⟩ : Submodule.span ℤ {v}) = 0 := snf.bN.ext_elem fun i => Fin.elim0 i
      simpa using congrArg Subtype.val h0
    · exact hk
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (snf.bN ⟨0, hk⟩).2
  have h2 : snf.bN ⟨0, hk⟩ = s • (⟨v, hvN⟩ : Submodule.span ℤ {v}) :=
    Subtype.ext (by rw [Submodule.coe_smul]; exact hs.symm)
  have h1 : snf.bN.repr (snf.bN ⟨0, hk⟩) ⟨0, hk⟩ = 1 := by simp
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have hsu : s * s = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, h1⟩) with h | h <;> simp [h]
  have hv' : v = s • ((snf.bN ⟨0, hk⟩ : Submodule.span ℤ {v}) : Fin n → ℤ) := by
    rw [← hs, smul_smul, hsu, one_smul]
  let e := Equiv.swap (snf.f ⟨0, hk⟩) i0
  let bM' := snf.bM.reindex e
  refine ⟨(Pi.basisFun ℤ (Fin n)).toMatrix bM', bM'.toMatrix (Pi.basisFun ℤ (Fin n)),
    s * snf.a ⟨0, hk⟩, Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _,
    ?_, ?_⟩
  · intro h0
    apply hv
    rw [hv', snf.snf, smul_smul, h0, zero_smul]
  · have hb : (fun i => (Pi.basisFun ℤ (Fin n)).toMatrix bM' i i0) = snf.bM (snf.f ⟨0, hk⟩) := by
      funext i
      simp [Basis.toMatrix_apply, bM', e]
    rw [hb, mul_smul, ← snf.snf]
    exact hv'
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
