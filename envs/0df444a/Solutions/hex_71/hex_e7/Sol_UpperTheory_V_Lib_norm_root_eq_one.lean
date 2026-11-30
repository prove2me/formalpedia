-- Prove2me | solution 1 for UpperTheory.V.Lib.norm_root_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:37:03.692162+00:00
-- url     : https://prove2.me/submissions/66607a4f-361c-4eb1-a5bf-baedfddfca9e

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_d3.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_IntCrit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Lib
open scoped Matrix
namespace UpperTheory.V.Lib
theorem _root_.solution {Γ k : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [NormedField k] {n : ℕ}
    (r : Γ →* GL (Fin n) k) (hr : Continuous r) (g : Γ) (b : k)
    (hb : (r g : Matrix (Fin n) (Fin n) k).charpoly.IsRoot b) : ‖b‖ = 1 := by
  rw [IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hb
  obtain ⟨v, hv, e⟩ := hb
  have e1 : (r g : Matrix (Fin n) (Fin n) k) *ᵥ v = b • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  let f : Γ → ℝ := fun s => ‖(r s : Matrix (Fin n) (Fin n) k) *ᵥ v‖
  have hf : Continuous f := ((Units.continuous_val.comp hr).matrix_mulVec continuous_const).norm
  have hpos : ∀ s, 0 < f s := fun s => norm_pos_iff.2 fun h0 => hv (by
    have := congrArg (fun y => (r s⁻¹ : Matrix (Fin n) (Fin n) k) *ᵥ y) h0
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] using this)
  have hm : ∀ s, f (s * g) = ‖b‖ * f s := fun s => by
    simp only [f, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, norm_smul]
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMaxOn ⟨1, trivial⟩ hf.continuousOn
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMinOn ⟨1, trivial⟩ hf.continuousOn
  have h1 : f (s * g) ≤ f s := hs trivial
  have h2 : f t ≤ f (t * g) := ht trivial
  rw [hm] at h1 h2
  have := hpos s
  have := hpos t
  apply le_antisymm <;> nlinarith
end UpperTheory.V.Lib
