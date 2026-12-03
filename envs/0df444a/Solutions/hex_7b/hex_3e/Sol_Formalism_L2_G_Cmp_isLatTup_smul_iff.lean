-- Prove2me | solution 1 for Formalism.L2.G.Cmp.isLatTup_smul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:51.904509+00:00
-- url     : https://prove2.me/submissions/1b8b6f97-5941-45ef-b33a-fccfefb9ecc4

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_99.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsLatTupSmulIff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_1a.hex_0a.Thm_Formalism_L2_G_Cmp_colSpan_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.G.Cmp
theorem _root_.solution {p : ℕ} {G : GAtP p} (i : G.comp) (γ : (G.lev i).Γ) (L : G.P.Tup) :
    G.P.IsLatTup ((G.lev i).smul γ L) ↔ G.P.IsLatTup L := by
  constructor
  · intro h v
    obtain ⟨g', hg', hL⟩ := h v
    refine ⟨(((G.lev i).act v γ)⁻¹ : GL (Fin (G.P.m + 1)) (G.P.Qq v)).1 * g', ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 ((G.lev i).act v γ)⁻¹.isUnit).mul hg'
    · have hinj : Function.Injective ((Matrix.mulVecLin (((G.lev i).act v γ : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
          Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))).restrictScalars (G.P.W v)) :=
        Matrix.mulVec_injective_of_isUnit ((G.lev i).act v γ).isUnit
      apply Submodule.map_injective_of_injective hinj
      rw [colSpan_map, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      exact hL
  · intro h v
    obtain ⟨g, hg, hL⟩ := h v
    refine ⟨((G.lev i).act v γ).1 * g, ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 ((G.lev i).act v γ).isUnit).mul hg
    · show (L v).map _ = _
      rw [hL, colSpan_map]
end Formalism.L2.G.Cmp
