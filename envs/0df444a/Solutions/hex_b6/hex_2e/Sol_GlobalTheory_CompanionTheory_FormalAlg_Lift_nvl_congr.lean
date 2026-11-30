-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:23.994921+00:00
-- url     : https://prove2.me/submissions/81763bf3-17e8-4c88-a602-a5a8859af283

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_3c.hex_56.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_unit_mul
import Theorems.hex_9a.hex_2e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_rs_eq_inf
import Theorems.hex_73.hex_7b.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_mem_nvl_iff
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_le
import Theorems.hex_9f.hex_ef.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_chart
import Theorems.hex_9a.hex_08.Thm_GlobalTheory_AbLaw_SecOn_coord_congr
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
variable {X X' : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {L M : LB X} {V : X.Opens} (hL : L.IsLB) (hM : M.IsLB) (w : LB.Iso L M)
    (hw : w.IsGen) (s : SecOn L V) : nvl (SecOn.congr hL hM w hw V s) = nvl s := by
  ext p
  show p ∈ nvl (SecOn.congr hL hM w hw V s) ↔ p ∈ nvl s
  by_cases hp : p ∈ V
  · obtain ⟨a, ha⟩ := exists_chart hM p
    obtain ⟨b, hb⟩ := exists_chart hL p
    rw [mem_nvl_iff _ a ⟨hp, ha⟩, mem_nvl_iff _ b ⟨hp, hb⟩]
    let O : X.Opens := (V ⊓ M.U a) ⊓ (V ⊓ L.U b)
    have hO : p ∈ O := ⟨⟨hp, ha⟩, ⟨hp, hb⟩⟩
    have h : O ≤ M.U a ⊓ L.U b := inf_le_inf inf_le_right inf_le_right
    have e := SecOn.coord_congr hL hM w hw s a b (O := O) inf_le_left inf_le_right h
    have e' : rs X (inf_le_left : O ≤ V ⊓ M.U a) (GlobalTheory.LB.coord (SecOn.congr hL hM w hw V s) a) =
       ((Units.map (rs X h).toMonoidHom (show Γ(X, M.U a ⊓ L.U b)ˣ from w.s (a, b)) : Γ(X, O)ˣ) : Γ(X, O)) *
         rs X (inf_le_right : O ≤ V ⊓ L.U b) (GlobalTheory.LB.coord s b) := e
    have e2 := congrArg X.basicOpen e'
    rw [basicOpen_unit_mul, basicOpen_rs_eq_inf, basicOpen_rs_eq_inf] at e2
    constructor
    · intro hh
      have : p ∈ O ⊓ X.basicOpen (GlobalTheory.LB.coord (SecOn.congr hL hM w hw V s) a) := ⟨hO, hh⟩
      rw [e2] at this
      exact this.2
    · intro hh
      have : p ∈ O ⊓ X.basicOpen (GlobalTheory.LB.coord s b) := ⟨hO, hh⟩
      rw [← e2] at this
      exact this.2
  · exact ⟨fun h => absurd (nvl_le _ h) hp, fun h => absurd (nvl_le _ h) hp⟩
end GlobalTheory.CompanionTheory.FormalAlg.Lift
