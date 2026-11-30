-- Prove2me | solution 1 for GlobalTheory.DenseGlue.exists_cmp_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:12:47.081824+00:00
-- url     : https://prove2.me/submissions/829349a0-21c8-42ce-b7b3-e751044630bf

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {P : Scheme.{0}} {D W₁ W₂ : P.Opens} {L M L₀ : LB P} (h₀ : IsOn D L₀)
    (v : Cmp W₁ L L₀) (v' : Cmp W₂ M L₀) (hv : IsoOn W₁ L L₀ v) (hv' : IsoOn W₂ M L₀ v')
    (h₁ : ∀ a, ∀ x ∈ D, x ∈ L.U a → x ∈ W₁) (h₂ : ∀ b, ∀ x ∈ D, x ∈ M.U b → x ∈ W₂)
    (s₁ : ∀ a, ∀ x ∈ L.U a, gm (𝟙 P) x _ (L.g a a) = 1) (s₂ : ∀ a, ∀ x ∈ M.U a, gm (𝟙 P) x _ (M.g a a) = 1) :
    ∃ u : Cmp D L M, ∀ x ∈ D, ∀ a b d, x ∈ L.U a → x ∈ M.U b → x ∈ L₀.U d →
      gm (𝟙 P) x _ (u a b) * gm (𝟙 P) x _ (v' b d) = gm (𝟙 P) x _ (v a d) := by
  have H : ∀ a b, ∃ u : Γ(P, D ⊓ (L.U a ⊓ M.U b))ˣ, ∀ x ∈ D, ∀ d, x ∈ L.U a → x ∈ M.U b → x ∈ L₀.U d →
      gm (𝟙 P) x _ u * gm (𝟙 P) x _ (v' b d) = gm (𝟙 P) x _ (v a d) := fun a b ↦ by
    let O : L₀.ι → P.Opens := fun d ↦ (D ⊓ (L.U a ⊓ M.U b)) ⊓ L₀.U d
    have l₁ : ∀ d, O d ≤ W₁ ⊓ (L.U a ⊓ L₀.U d) := fun d x hx ↦ ⟨h₁ a x hx.1.1 hx.1.2.1, hx.1.2.1, hx.2⟩
    have l₂ : ∀ d, O d ≤ W₂ ⊓ (M.U b ⊓ L₀.U d) := fun d x hx ↦ ⟨h₂ b x hx.1.1 hx.1.2.2, hx.1.2.2, hx.2⟩
    let t : ∀ d, Γ(P, O d)ˣ := fun d ↦ res (l₁ d) (v a d) * (res (l₂ d) (v' b d))⁻¹
    have ht : ∀ d, ∀ x ∈ O d, gm (𝟙 P) x _ (t d) = gm (𝟙 P) x _ (v a d) * (gm (𝟙 P) x _ (v' b d))⁻¹ :=
      fun d x hx ↦ by rw [map_mul, map_inv, gm_res _ x (l₁ d) hx, gm_res _ x (l₂ d) hx]
    obtain ⟨u, hu⟩ := glue_unit (D ⊓ (L.U a ⊓ M.U b)) O (fun _ ↦ inf_le_left) (fun x hx ↦ by
      obtain ⟨d, hd⟩ := h₀.cov x hx.1
      exact Opens.mem_iSup.2 ⟨d, hx, hd⟩) t fun d d' x hx ↦ by
        have k₁ := hv x (l₁ d hx.1).1 a a d d' hx.1.1.2.1 hx.1.1.2.1 hx.1.2 hx.2.2
        have k₂ := hv' x (l₂ d hx.1).1 b b d d' hx.1.1.2.2 hx.1.1.2.2 hx.1.2 hx.2.2
        rw [s₁ a x hx.1.1.2.1, one_mul] at k₁
        rw [s₂ b x hx.1.1.2.2, one_mul] at k₂
        rw [ht d x hx.1, ht d' x hx.2, ← k₁, ← k₂, mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
    refine ⟨u, fun x hx d ha hb hd ↦ ?_⟩
    have hO : x ∈ O d := ⟨⟨hx, ha, hb⟩, hd⟩
    rw [← gm_res _ x (inf_le_left : O d ≤ _) hO, hu, ht d x hO, inv_mul_cancel_right]
  choose u hu using H
  exact ⟨u, fun x hx a b d ↦ hu a b x hx d⟩
end GlobalTheory.DenseGlue
