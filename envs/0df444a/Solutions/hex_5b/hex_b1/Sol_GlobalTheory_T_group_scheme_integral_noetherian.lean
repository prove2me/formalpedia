-- Prove2me | solution 1 for GlobalTheory.T.group_scheme_integral_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:19.016305+00:00
-- url     : https://prove2.me/submissions/35f7aee3-5007-4363-ac27-79cef941398e

import Mathlib
import Definitions.hex_7a.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupSchemeIntegralNoetherian
import Mathlib
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmpleCubSpFibre
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupSchemeIntegralNoetherianStatement
import Theorems.hex_17.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_semiAb_props

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.Reg
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] (G : Over (Sp (𝓞 L))) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → IsIntegral G.left ∧ ∀ W : G.left.Opens, IsAffineOpen W → IsNoetherianRing Γ(G.left, W) ∧ (sc G.hom W).FiniteType ∧ ∀ p : Ideal (𝓞 L), p.IsMaximal → ∀ a b : Γ(G.left, W), a * b ∈ p.map (sc G.hom W) → a ∈ p.map (sc G.hom W) ∨ b ∈ p.map (sc G.hom W) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Sl.Reg.semiAb_props | exact GlobalTheory.CompanionTheory.Ar.Sl.Reg.semiAb_props | (intros; apply GlobalTheory.CompanionTheory.Ar.Sl.Reg.semiAb_props <;> assumption)
