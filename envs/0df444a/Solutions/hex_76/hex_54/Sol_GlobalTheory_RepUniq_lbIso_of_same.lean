-- Prove2me | solution 1 for GlobalTheory.RepUniq.lbIso_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:05:09.018701+00:00
-- url     : https://prove2.me/submissions/dc87fdf0-1748-4e0a-803d-7dd256ae5946

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_52.hex_10.Thm_GlobalTheory_RepUniq_frame_chart
import Theorems.hex_01.hex_fa.Thm_GlobalTheory_RepUniq_resG_pull_g
import Theorems.hex_bd.hex_8e.Thm_GlobalTheory_RepUniq_noZero_chart
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE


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
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
variable {M : LB X} {th : σ → M.Sec} {M' : LB X'} {th' : σ → M'.Sec} {M'' : LB X''} {th'' : σ → M''.Sec}
  {x : T ⟶ X} {x' : T ⟶ X'} {x'' : T ⟶ X''}
variable {R : Type} [CommRing R] {I I' : Ideal (MvPolynomial σ R)} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R}
namespace GlobalTheory.RepUniq
theorem _root_.solution (h : ProjRep I s M th) {e : X ⟶ X'} (H : Same M th (𝟙 X) M' th' e) :
    LBIso M (M'.pull e) := by
  let B := M'.pull e
  have key : ∀ p : (PUnit → M'.ι) × M.ι, ∃ u : Γ(X, B.U p.1 ⊓ M.U p.2), IsUnit u ∧ ∀ i,
      (e.appLE _ _ (inf_le_left.trans (pull_U M' e p.1).le)).hom ((th' i).f (p.1 ⟨⟩)) =
        u * resG X inf_le_right ((th i).f p.2) := fun p =>
    ((noZero_chart h p.2).res inf_le_right).glue fun t ht => by
      obtain ⟨W, hW, f, h₁, h₂⟩ := H t
      have hp : B.U p.1 ⊓ M.U p.2 ≤ 𝟙 X ⁻¹ᵁ M.U p.2 := inf_le_right
      obtain ⟨c, hc, e₁⟩ := ((frame_chart (th := th) (x := 𝟙 X) p.2 hp).res inf_le_right).ratio
        (h₁.res (inf_le_left : W ⊓ (B.U p.1 ⊓ M.U p.2) ≤ W))
      obtain ⟨d, hd, e₂⟩ := (h₂.res (inf_le_left : W ⊓ (B.U p.1 ⊓ M.U p.2) ≤ W)).ratio
        ((frame_chart (p.1 ⟨⟩) (inf_le_left.trans (pull_U M' e p.1).le)).res inf_le_right)
      refine ⟨W ⊓ (B.U p.1 ⊓ M.U p.2), inf_le_right, ⟨hW, ht⟩, d * c, hd.mul hc, fun i => (e₂ i).trans ?_⟩
      rw [mul_assoc]
      exact congrArg (d * ·) (e₁ i)
  choose u hu E using key
  refine ⟨⟨fun p => (hu p).unit⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨p', q'⟩
  have hp : B.U p ⊓ M.U q ⊓ (B.U p' ⊓ M.U q') ≤ B.U p := inf_le_left.trans inf_le_left
  have hq : B.U p ⊓ M.U q ⊓ (B.U p' ⊓ M.U q') ≤ M.U q := inf_le_left.trans inf_le_right
  have hp' : B.U p ⊓ M.U q ⊓ (B.U p' ⊓ M.U q') ≤ B.U p' := inf_le_right.trans inf_le_left
  have hq' : B.U p ⊓ M.U q ⊓ (B.U p' ⊓ M.U q') ≤ M.U q' := inf_le_right.trans inf_le_right
  have key : res (le_inf hp hq) (hu (p, q)).unit * res (le_inf hq hq') (M.g q q') =
      res (le_inf hp hp') (B.g p p') * res (le_inf hp' hq') (hu (p', q')).unit := by
    refine Units.ext ?_
    change resG X (le_inf hp hq) (u (p, q)) * resG X (le_inf hq hq') (M.g q q').val =
      resG X (le_inf hp hp') (B.g p p').val * resG X (le_inf hp' hq') (u (p', q'))
    refine ((noZero_chart h q').res hq').cancel fun i => ?_
    have e₁ := congrArg (resG X (le_inf hp hq)) (E (p, q) i)
    have e₂ := congrArg (resG X (le_inf hp' hq')) (E (p', q') i)
    rw [map_mul, resG_resG, resG_appLE] at e₁ e₂
    rw [mul_assoc, mul_assoc, ← sec_compat (th i) q q' hq hq', ← e₁, ← e₂, resG_pull_g e p p' hp hp']
    exact appLE_compat _ _ _ _ _ _
  change res (le_inf hp hq) (hu (p, q)).unit =
    res (le_inf hp hp') (B.g p p') * (res (le_inf hq hq') (M.g q q'))⁻¹ * res (le_inf hp' hq') (hu (p', q')).unit
  rw [mul_right_comm, ← key, mul_inv_cancel_right]
end GlobalTheory.RepUniq
