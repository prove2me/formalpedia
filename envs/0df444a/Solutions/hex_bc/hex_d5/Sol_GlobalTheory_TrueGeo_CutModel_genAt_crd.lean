-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.genAt_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:48:43.59576+00:00
-- url     : https://prove2.me/submissions/eb2a7823-b65e-4a65-9fb2-81a66bba120f

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_e6.hex_02.Thm_GlobalTheory_TrueGeo_CutModel_genAt_iff
import Theorems.hex_04.hex_7f.Thm_GlobalTheory_ProjVar_Var_generatesAt_coordFn_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)
omit [NumberField F]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution (x : (proj F N).X) (k : Fin (N + 1)) :
    GenAt (proj F N) (crd F N) x k ↔ (proj F N).ι x ∈ chart F N k :=
  (genAt_iff _ _ ((proj F N).bpf_hyp _) x k).trans ((proj F N).generatesAt_coordFn_iff _ k x)
end GlobalTheory.TrueGeo.CutModel
