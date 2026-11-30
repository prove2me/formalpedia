-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.mem_nvl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:16.416794+00:00
-- url     : https://prove2.me/submissions/df1ea75a-d1e5-42ef-9343-c109a2f71d30

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_3c.hex_56.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_unit_mul
import Theorems.hex_9a.hex_2e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_rs_eq_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {M : LB X} {V : X.Opens} (s : SecOn M V) {p : X} (i : M.ι)
    (hp : p ∈ V ⊓ M.U i) : p ∈ nvl s ↔ p ∈ X.basicOpen (GlobalTheory.LB.coord s i) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    have hpj : p ∈ V ⊓ M.U j := X.basicOpen_le _ hj
    let W : X.Opens := (V ⊓ M.U i) ⊓ (V ⊓ M.U j)
    have hpW : p ∈ W := ⟨hp, hpj⟩
    have hij : W ≤ M.U i ⊓ M.U j := inf_le_inf inf_le_right inf_le_right
    have e := GlobalTheory.LB.coord_rel s i j (W := W) inf_le_left inf_le_right hij
    have e' : rs X (inf_le_left : W ≤ V ⊓ M.U i) (GlobalTheory.LB.coord s i) =
        ((Units.map (rs X hij).toMonoidHom (M.g i j) : Γ(X, W)ˣ) : Γ(X, W)) * rs X (inf_le_right : W ≤ V ⊓ M.U j) (GlobalTheory.LB.coord s j) := e
    have e2 := congrArg X.basicOpen e'
    rw [basicOpen_unit_mul, basicOpen_rs_eq_inf, basicOpen_rs_eq_inf] at e2
    have : p ∈ W ⊓ X.basicOpen (GlobalTheory.LB.coord s j) := ⟨hpW, hj⟩
    rw [← e2] at this
    exact this.2
  · intro h
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, h⟩
end GlobalTheory.CompanionTheory.FormalAlg.Lift
