-- Prove2me | solution 1 for GlobalTheory.TwLangAb.finite_nsmul_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:32:57.702367+00:00
-- url     : https://prove2.me/submissions/3c56ddf5-585d-4a75-bfcf-6415ed9935eb

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwLangAb
namespace GlobalTheory.TwLangAb
theorem _root_.solution {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (r : ℕ) (hr : 0 < r)
    (T : Set A) (hT : T.Finite) : {a : A | r • a ∈ T}.Finite := by
  let K : AddSubgroup A := (nsmulAddMonoidHom r : A →+ A).ker
  have h0 : Module.Finite ℤ (AddSubgroup.toIntSubmodule K) := inferInstance
  have h1 : Module.Finite ℤ K := h0
  have h2 : AddGroup.FG K := Module.Finite.iff_addGroup_fg.mp h1
  have hKf : Finite K := by
    refine AddCommGroup.finite_of_fg_isAddTorsion _ fun x => ?_
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨r, hr, ?_⟩
    apply Subtype.ext
    have hx : (nsmulAddMonoidHom r : A →+ A) (x : A) = 0 := AddMonoidHom.mem_ker.mp x.2
    simpa using hx
  have hKs : (K : Set A).Finite := Set.finite_coe_iff.mp hKf
  change ((fun a : A => r • a) ⁻¹' T).Finite
  refine hT.preimage' fun b _ => ?_
  by_cases hb : ∃ a0 : A, r • a0 = b
  · obtain ⟨a0, rfl⟩ := hb
    refine (hKs.image (fun k => a0 + k)).subset ?_
    intro a ha
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha
    refine ⟨a - a0, ?_, by simp⟩
    show a - a0 ∈ K
    simp [K, smul_sub, ha]
  · have : (fun a : A => r • a) ⁻¹' {b} = ∅ := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hb ⟨a, h⟩
    rw [this]; exact Set.finite_empty
end GlobalTheory.TwLangAb
