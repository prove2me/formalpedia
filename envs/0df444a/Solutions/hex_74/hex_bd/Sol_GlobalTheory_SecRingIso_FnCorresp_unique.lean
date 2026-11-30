-- Prove2me | solution 1 for GlobalTheory.SecRingIso.FnCorresp.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:09:32.129034+00:00
-- url     : https://prove2.me/submissions/8af44a56-f00f-4526-806a-6a10a83c9fc0

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_SecRingIso_exists_ch
import Theorems.hex_3b.hex_09.Thm_GlobalTheory_SecRingIso_sv_mul
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
variable {hn : 1 ≤ n} {s : H0 L' n}
namespace GlobalTheory.SecRingIso
namespace FnCorresp
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (hM : PresMul θ)
    {f : Γ(X, nonzeroLocus (θ n hn s))} {g g' : Γ(X', nonzeroLocus s)} (h : FnCorresp θ hn s f g)
    (h' : FnCorresp θ hn s f g') : g = g' := by
  obtain ⟨k, hk, t, u, hu, -, hf, hg⟩ := h
  obtain ⟨k', hk', t', u', hu', -, hf', hg'⟩ := h'
  have hkk : 1 ≤ k + k' := hk.trans (Nat.le_add_right _ _)
  obtain ⟨p, hp, hp'⟩ := hM.exists_mul hk hk' hkk rfl t u'
  obtain ⟨q, hq, hq'⟩ := hM.exists_mul hk hk' hkk rfl u t'
  refine fn_ext fun x hx => ?_
  obtain ⟨j, hj⟩ := exists_ch hx
  have e := hM.transfer hL hn hkk s p q (fun y i hy hi => by
    rw [sv_mul hp' (𝟙 X) y hi, sv_mul hq' (𝟙 X) y hi, hf y i hy hi, hf' y i hy hi]; ring) x j hx hj
  rw [sv_mul hp (𝟙 X') x hj, sv_mul hq (𝟙 X') x hj, hg x j hx hj, hg' x j hx hj] at e
  refine (((mem_iff u (𝟙 X') x hj).1 (hu hx)).mul ((mem_iff u' (𝟙 X') x hj).1 (hu' hx))).mul_left_cancel ?_
  linear_combination e
end FnCorresp
end GlobalTheory.SecRingIso
