-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.theta_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:18:52.111296+00:00
-- url     : https://prove2.me/submissions/9282eb7d-b71b-47ea-b2f9-b2badc1fb8de

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_05.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_chart_iff
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_frame_ne
import Theorems.hex_e6.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_hol_lp
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
variable {u}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (hL : L.IsLB) {N : ℕ} {s : LB.Sec (Out.powOver A L ⊤ N)}
    {Θ : (Fin g → ℂ) → ℂ}
    (hΘ : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θ z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (s.f j) / ∏ k, u.fr (j k) z) :
    Differentiable ℂ Θ := fun z => by
  obtain ⟨j, hj⟩ := exists_chart (L := L) hL N (u.ex z)
  obtain ⟨ho, hd⟩ := hol_lp u _ (s.f j)
  have hn := ho.mem_nhds hj
  have hF : DifferentiableOn ℂ (fun w => ∏ k, u.fr (j k) w)
      {w | ⊤ ≤ (lp (u.ex w)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j} :=
    by
    have key : ∀ t : Finset (Fin N), DifferentiableOn ℂ (fun w => ∏ k ∈ t, u.fr (j k) w)
        {w | ⊤ ≤ (lp (u.ex w)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j} := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using differentiableOn_const (1 : ℂ)
      | insert a t ha ih =>
        simp only [Finset.prod_insert ha]
        exact ((u.fr_hol _).mono fun w hw => (chart_iff _ j).1 hw a).mul ih
    exact key _
  have hq := (hd.differentiableAt hn).mul ((hF.differentiableAt hn).inv (frame_ne u z j hj))
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [hn] with w hw
  exact (hΘ w j hw).trans (div_eq_mul_inv _ _)
end GlobalTheory.CompanionTheory.Ar.SecTheta
