-- Prove2me | solution 1 for UpperTheory.P2.gch_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:56:03.604824+00:00
-- url     : https://prove2.me/submissions/5ba2ad1b-6c6b-40ae-b885-d1976466b8d9

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_34.hex_4e.Thm_UpperTheory_P2_gch_sections
import Theorems.hex_36.hex_07.Thm_UpperTheory_P2_span_pair
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_e6.hex_d7.Thm_GlobalTheory_EtC_FreeMonoEpi_map_res
import Theorems.hex_56.hex_41.Thm_UpperTheory_P2_map_res
import Theorems.hex_ce.hex_46.Thm_UpperTheory_P2_vx_res
import Theorems.hex_6f.hex_3d.Thm_UpperTheory_locally_isUnit_or_isUnit_of_span_pair_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
namespace UpperTheory.P2
theorem _root_.solution {p : ℕ} {U : Scheme.{0}} (y : Sx (E ⨯ Dv 2) p U) :
    Loc U fun V g => (∃ z : Sx (WS E A1) p V, z.map (gch 0) = y.res g) ∨ ∃ z : Sx (WS E A1) p V, z.map (gch 1) = y.res g := by
  obtain ⟨S, hS, hP⟩ := UpperTheory.locally_isUnit_or_isUnit_of_span_pair_eq_top U _ _ (span_pair (vx (y.map prod.snd) 0))
  refine ⟨S, hS, fun V g hg => ?_⟩
  have key : ∀ b : Fin 2, IsUnit (g.appTop.hom ((vx (y.map prod.snd) 0).1 b)) →
      ∃ z : Sx (WS E A1) p V, z.map (gch b) = y.res g := by
    intro b hb
    refine gch_sections b _ ?_
    rw [map_res, vx_res]
    exact hb
  rcases hP V g hg with h | h
  · exact Or.inl (key 0 h)
  · exact Or.inr (key 1 h)
end UpperTheory.P2
