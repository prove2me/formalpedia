-- Prove2me | solution 1 for GlobalTheory.ZH.FreeNear.sum_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:20.394579+00:00
-- url     : https://prove2.me/submissions/bb7dcece-532b-415c-9227-8b609dfa2829

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_ZH_FreeNear_sum_char_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o A G B : Type} [CommRing o] [IsDomain o] [Ring A] [Algebra o A] [AddCommGroup G] [Fintype G]
  [AddCommGroup B]
namespace GlobalTheory.ZH.FreeNear
theorem _root_.solution [Fintype (G →+ B)] (ψ : AddChar B o) (hψ : ∀ a, ψ a = 1 → a = 0) (ρ : G → A)
    (hρ : ∀ t, (∀ c : G →+ B, c t = 0) → ρ t = 1) (u : o) (hu : u * (Fintype.card G : o) = 1) :
    ∑ c : G →+ B, u • ∑ t, ψ (-(c t)) • ρ t = 1 := by
  have h1 : ∀ t, (∑ c : G →+ B, ψ (-(c t))) • ρ t = (∑ c : G →+ B, ψ (-(c t))) • (1 : A) := by
    intro t
    by_cases h : ∀ c : G →+ B, c t = 0
    · rw [hρ t h]
    · have h2 := sum_char_comp ψ hψ (-(AddMonoidHom.eval (M := G) (N := B) t))
      rw [if_neg (fun h0 => h fun c => by simpa using DFunLike.congr_fun h0 c)] at h2
      simp only [AddMonoidHom.neg_apply, AddMonoidHom.eval_apply_apply] at h2
      rw [h2, zero_smul, zero_smul]
  have h3 : ∀ c : G →+ B, ∑ t, ψ (-(c t)) = if c = 0 then (Fintype.card G : o) else 0 := by
    intro c
    simpa using sum_char_comp ψ hψ (-c)
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul, h1]
  rw [Finset.sum_comm]
  simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [smul_smul, hu, one_smul]
end GlobalTheory.ZH.FreeNear
