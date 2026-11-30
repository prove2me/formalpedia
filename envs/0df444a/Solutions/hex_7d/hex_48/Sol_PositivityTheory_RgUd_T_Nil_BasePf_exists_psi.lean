-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.BasePf.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:59.274133+00:00
-- url     : https://prove2.me/submissions/16f918ae-aa6d-4969-b9ae-54dd3148efd5

import Definitions.hex_e8.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IsOpenCball1
import Definitions.hex_d3.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_PieceMem
import Definitions.hex_b1.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IsOpenOrbit
import Theorems.hex_d4.hex_15.Thm_PositivityTheory_RgUd_T_Nil_BasePf_uniq_eZ
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_52.hex_0b.Thm_PositivityTheory_RgUd_T_Nil_BasePf_one_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.BasePf
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.BasePf
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) (h0 : dB0 Z = 0)
    (e : Matrix (Fin n) (Fin n) k) (he : e ∈ Z) (hee : e * e = e)
    (hprim : ∀ u ∈ Z, u * e = u → u ≠ 0 → ∃ u' ∈ Z, u' * e = u' ∧ u' * u = e)
    (w : Fin n → k) (hw : e *ᵥ w = w) (hw0 : w ≠ 0) :
    ∃ ψ : (Fin n → k) →ₗ[k] Matrix (Fin n) (Fin n) k,
      ∀ v, ψ v ∈ Z ∧ ψ v * e = ψ v ∧ ψ v *ᵥ w = e *ᵥ v := by
  have hex : ∀ v : Fin n → k, ∃ u ∈ Z, u * e = u ∧ u *ᵥ w = e *ᵥ v := fun v =>
    one_dim Z hZ h0 e he hee hprim w (e *ᵥ v) hw hw0 (by rw [mulVec_mulVec, hee])
  choose φ hφZ hφe hφw using hex
  refine ⟨{ toFun := φ, map_add' := ?_, map_smul' := ?_ }, fun v => ⟨hφZ v, hφe v, hφw v⟩⟩
  · intro v1 v2
    apply uniq_eZ Z e hprim w hw hw0 _ _ (hφZ _) (Z.add_mem (hφZ v1) (hφZ v2))
      (hφe _) (by rw [add_mul, hφe, hφe])
    rw [hφw, add_mulVec, hφw, hφw, mulVec_add]
  · intro c v
    apply uniq_eZ Z e hprim w hw hw0 _ _ (hφZ _) (Z.smul_mem (hφZ v) c)
      (hφe _) (by rw [smul_mul_assoc, hφe])
    rw [hφw, smul_mulVec, hφw, mulVec_smul]
end PositivityTheory.RgUd.T.Nil.BasePf
