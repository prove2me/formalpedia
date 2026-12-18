-- Prove2me | solution 1 for GlobalTheory.T.flag_dim_eq_shimura_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:00.102838+00:00
-- url     : https://prove2.me/submissions/2c6f13fb-c56c-46d3-98ea-7ae69356ced8

import Mathlib
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDim
import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDimStatement
import Theorems.hex_0f.hex_e0.Thm_GlobalTheory_ShFam_SigDim_dim_add_sum_choose_eq_dimFl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j), S.Dw.dim + ∑ τ, (S.Dw.mult τ).choose 2 = Formalism.DegreeFormula.dimFl D.what₂.Tau N := by
  first | exact @GlobalTheory.ShFam.SigDim.dim_add_sum_choose_eq_dimFl | exact GlobalTheory.ShFam.SigDim.dim_add_sum_choose_eq_dimFl | (intros; apply GlobalTheory.ShFam.SigDim.dim_add_sum_choose_eq_dimFl <;> assumption)
end _root_.GlobalTheory.T
