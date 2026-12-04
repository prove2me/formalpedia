-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.comm_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:11.46716+00:00
-- url     : https://prove2.me/submissions/b2bb65d1-c9ff-4608-b851-5e9c7d9ab244

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_e5.hex_d9.Thm_GlobalTheory_CompanionTheory_LocCmp_o_mk
import Theorems.hex_f1.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_LocCmp_mid___e7a94f23fbff
import Theorems.hex_da.hex_a1.Thm_GlobalTheory_CompanionTheory_LocCmp_rho_ev
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
variable (m : QMor Φ Φ' c) {d : ℕ} {E : Frame Φ (d + 1)} {E' : Frame Φ' (d + 1)}
  {e : E.D ⟶ m.G.obj E'.D} (he : m.Fr E E' e) (Q : Poly Φ) (Q' : Poly Φ')
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (B B' : IdF Φ'.A) (hB : ∀ T, c.S T ≤ B.S T) (hB' : ∀ T, c.S T ≤ B'.S T)
    (β₀ : Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A)
    (hβ₀ : ∀ (X : Pt E) (c c' : ℕ →₀ Φ.A.obj X.T), (∀ k, c' k = c (k + 1)) →
        (β₀.app X).hom (c.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) =
          c'.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T))
    (β' : Cut.P0 Q' ⋙ Cut.U E' ⋙ sq (IdF.top Φ'.A) B ⟶ Cut.P0 Q' ⋙ Cut.U E' ⋙ sq (IdF.top Φ'.A) B')
    (hβ' : ∀ (X : Pt E') (c c' : ℕ →₀ Φ'.A.obj X.T) (z : sqM (IdF.top Φ'.A) B (Q'.P X.T)) (z' : sqM (IdF.top Φ'.A) B' (Q'.P X.T)),
        (∀ k, c' k = c (k + 1)) →
        z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ'.A.map (Q'.j X.T)).hom y * Φ'.dp k (Q'.X X.T)) →
        z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ'.A.map (Q'.j X.T)).hom y * Φ'.dp k (Q'.X X.T)) →
        (β'.app X).hom z = z')
    (X : Pt E') (x : Φ.A.obj (Q.P (m.G.obj X.T))) :
    (mid m B' hB' he Q Q').τ X ((β₀.app ((Gpt m E E' e).obj X)).hom x) = (β'.app X).hom ((mid m B hB he Q Q').τ X x) := by
  classical
  obtain ⟨cc, rfl⟩ := Q.span (m.G.obj X.T) x
  let g : Φ.A.obj (m.G.obj X.T) → Φ'.A.obj X.T :=
    fun u => if u = 0 then 0 else Classical.choose (Ideal.Quotient.mk_surjective (m.ρ X.T u))
  have g0 : g 0 = 0 := if_pos rfl
  have hg : ∀ u, m.ρ X.T u = Ideal.Quotient.mk _ (g u) := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [g0, map_zero, map_zero]
    · simp only [g, if_neg hu]
      exact (Classical.choose_spec (Ideal.Quotient.mk_surjective (m.ρ X.T u))).symm
  let sc : ℕ →₀ Φ.A.obj (m.G.obj X.T) := GlobalTheory.CompanionTheory.PolySes.sh cc
  have e1 := hβ₀ ((Gpt m E E' e).obj X) cc sc (fun k => rfl)
  refine Eq.symm (hβ' X (cc.mapRange g g0) (sc.mapRange g g0) _ _ (fun k => ?_) ?_ ?_)
  · simp only [Finsupp.mapRange_apply]
    rfl
  · rw [mid_τ]
    exact o_mk m B hB _ _ _ (rho_ev m he Q Q' X cc _ fun k => by rw [Finsupp.mapRange_apply]; exact hg _)
  · rw [mid_τ]
    refine o_mk m B' hB' _ _ _ ?_
    erw [e1]
    exact rho_ev m he Q Q' X sc _ fun k => by rw [Finsupp.mapRange_apply]; exact hg _
end GlobalTheory.CompanionTheory.LocCmp
