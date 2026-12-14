-- Prove2me | solution 2 for NoLowDegTest.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:45:00.094156+00:00
-- url     : https://prove2.me/submissions/3f340219-00f4-4070-a406-7186ce9687d7

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_484ae287

theorem vanIdeal_eq {m q : ℕ} [Fact q.Prime] (d : ℤ) (A : Set (Fin m → ZMod q)) :
    vanIdeal m q d A = (Submodule.span (ZMod q) (evalE m q d '' A)).dualCoannihilator := by
  apply SetLike.ext'
  rw [Submodule.coe_dualCoannihilator_span]
  ext f
  simp only [vanIdeal, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hf a ha
    have := congrFun hf ⟨a, ha⟩
    simpa [punc] using this
  · intro hf
    funext ⟨a, ha⟩
    simpa [punc] using hf a ha

end P2M_484ae287

theorem solution {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q))
    (x : Fin m → ZMod q) :
    x ∈ clD m q d A ↔ evalE m q d x ∈ Submodule.span (ZMod q) (evalE m q d '' A) := by
  conv_rhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Submodule.span (ZMod q) (evalE m q d '' A))]
  rw [Submodule.mem_dualAnnihilator, ← P2M_484ae287.vanIdeal_eq]
  rfl

