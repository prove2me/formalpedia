-- Prove2me | solution 1 for GlobalTheory.AdelicU.isRestrGroup_GAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:50.214495+00:00
-- url     : https://prove2.me/submissions/5f0e0c08-1f5d-4f55-866f-637555692fd3

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Theorems.hex_19.hex_a8.Thm_GlobalTheory_AdelicU_comp_glue
import Theorems.hex_fc.hex_69.Thm_GlobalTheory_AdelicU_isCompact_of_ext
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_42.hex_eb.Thm_GlobalTheory_AdelicU_continuous_projArch
import Theorems.hex_89.hex_3c.Thm_GlobalTheory_AdelicU_isCompact_levelOff
import Theorems.hex_12.hex_bb.Thm_GlobalTheory_AdelicU_isOpen_levelOpen
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
variable [Submodule.IsLattice E L]
namespace GlobalTheory.AdelicU
theorem _root_.solution : IsRestrGroup (projArch σ J) (proj σ J) (stabLoc σ J L) where
  cont_p := continuous_projArch σ J
  cont_q := continuous_proj σ J
  isOpen_K := isOpen_stabLoc σ J L
  isOpen_all := by
    convert isOpen_levelOpen σ J L using 1
    exact Set.ext fun _ => mem_levelOpen.symm
  isCompact_cyl S A B hA hB := by
    have hc := ((((isCompact_univ_pi hA).image (continuous_embArchPi σ J)).image (continuous_ofInf σ J)).mul
      ((isCompact_univ_pi fun v : S => hB v v.2).image (continuous_embAt σ J S))).mul (isCompact_levelOff σ J L S)
    refine isCompact_of_ext hc fun g => ?_
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨e1, e2, e3⟩ := comp_glue (fun w => projArch σ J w g) (projAt σ J S g)
      refine ⟨_, ⟨_, ⟨_, ⟨fun w => projArch σ J w g, fun w _ => h1 w, rfl⟩, rfl⟩, _,
        ⟨projAt σ J S g, fun v _ => h2 v v.2, rfl⟩, rfl⟩, _⁻¹ * g,
        mem_levelOff.2 ⟨mem_finPts_iff_forall.2 fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩, mul_inv_cancel_left _ _⟩
      · rw [map_mul, map_inv, e1, inv_mul_cancel]
      · rw [map_mul, map_inv, e2 ⟨v, hv⟩, projAt_apply, inv_mul_cancel]
      · rw [map_mul, map_inv, e3 v hv, inv_one, one_mul]; exact h3 v hv
    · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, k, hk, rfl⟩
      obtain ⟨e1, e2, e3⟩ := comp_glue a b
      obtain ⟨k1, k2, k3⟩ := mem_levelOff.1 hk
      refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · rw [map_mul, e1, mem_finPts_iff_forall.1 k1, mul_one]; exact ha w trivial
      · rw [map_mul, e2 ⟨v, hv⟩, k2 v hv, mul_one]; exact hb ⟨v, hv⟩ trivial
      · rw [map_mul, e3 v hv, one_mul]; exact k3 v hv
  exists_comp S x y := ⟨_, (comp_glue x y).1, (comp_glue x y).2.1, fun v hv => by
    rw [(comp_glue x y).2.2 v hv]; exact one_mem _⟩
end GlobalTheory.AdelicU
