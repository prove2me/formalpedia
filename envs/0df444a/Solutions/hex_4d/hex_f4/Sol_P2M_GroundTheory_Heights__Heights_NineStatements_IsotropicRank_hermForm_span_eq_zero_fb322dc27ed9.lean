-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_hermForm_span_eq_zero_fb322dc27ed9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:53:57.790139+00:00
-- url     : https://prove2.me/submissions/7574f83a-8f64-4aef-9561-1a2fbb79bbc4

import Mathlib
import Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank
import Theorems.hex_0c.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_add_left_9c177d722982
import Theorems.hex_11.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_add_right_d8b1d4414565
import Theorems.hex_fd.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_smul_left_6fc858181623
import Theorems.hex_f2.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_smul_right_df3d2ef027d9
import Theorems.hex_bf.hex_28.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_left_640f991630f6
import Theorems.hex_05.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_zero_right_d344486cb79c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
namespace GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
theorem _root_.solution {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {N : ℕ}
    (H : Matrix (Fin N) (Fin N) Em) (S : Set (Fin N → Em)) (hS : ∀ v ∈ S, ∀ w ∈ S, hermForm Em H v w = 0) :
    ∀ x ∈ Submodule.span Em S, ∀ y ∈ Submodule.span Em S, hermForm Em H x y = 0 := by
  have h1 : ∀ v ∈ S, ∀ y ∈ Submodule.span Em S, hermForm Em H v y = 0 := by
    intro v hv y hy
    induction hy using Submodule.span_induction with
    | mem w hw => exact hS v hv w hw
    | zero => exact ShortIsotropic.hermForm_zero_right H v
    | add y y' _ _ h h' => rw [ShortIsotropic.hermForm_add_right, h, h', add_zero]
    | smul c y _ h => rw [ShortIsotropic.hermForm_smul_right, h, mul_zero]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem v hv => exact h1 v hv y hy
  | zero => exact ShortIsotropic.hermForm_zero_left H y
  | add x x' _ _ h h' => rw [ShortIsotropic.hermForm_add_left, h, h', add_zero]
  | smul c x _ h => rw [ShortIsotropic.hermForm_smul_left, h, mul_zero]
end GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
