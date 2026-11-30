-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isCoherent_pushforward_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:48.948798+00:00
-- url     : https://prove2.me/submissions/b9d96a77-5a21-4924-bfc9-a1f8dcc8a8e3

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Theorems.hex_89.hex_01.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_isAffineHom
import Theorems.hex_8d.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_of_affineCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [IsClosedImmersion i] {F : X.Modules}
    (hF : IsCoherent F) : IsCoherent ((Scheme.Modules.pushforward i).obj F) := by
  have := hF.1
  have := isQuasicoherent_pushforward_of_isAffineHom i F
  refine isCoherent_of_affineCover _ (fun V : Y.affineOpens => (V : Y.Opens)) (fun V => V.2)
    (iSup_affineOpens_eq_top Y) (fun V => ?_)
  have hfin := hF.2 _ (V.2.preimage i)
  obtain ⟨S, hS⟩ := hfin.fg_top
  have hsurj := Scheme.Hom.app_surjective i V V.2
  let S' : Finset Γ((Scheme.Modules.pushforward i).obj F, V) := S
  refine ⟨⟨S', ?_⟩⟩
  have key : ∀ x : Γ(F, i ⁻¹ᵁ (V : Y.Opens)),
      x ∈ Submodule.span Γ(X, i ⁻¹ᵁ (V : Y.Opens)) (S : Set Γ(F, i ⁻¹ᵁ (V : Y.Opens))) →
      (show Γ((Scheme.Modules.pushforward i).obj F, V) from x) ∈
        Submodule.span Γ(Y, V) (S' : Set Γ((Scheme.Modules.pushforward i).obj F, V)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      obtain ⟨c', rfl⟩ := hsurj c
      exact Submodule.smul_mem _ c' hx
  rw [eq_top_iff]
  intro m _
  exact key m (by rw [hS]; exact Submodule.mem_top)
end GroundTheory.Arith.SchemeCoh
