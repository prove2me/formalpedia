-- Prove2me | solution 1 for GlobalTheory.TrueGeo.OfLattice.valAt_secPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:56:06.20393+00:00
-- url     : https://prove2.me/submissions/f8921fd2-5302-49b0-9a04-d5c9d2ab8429

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_TrueGeo_OfModel_valAt_fnOf
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnOf
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfLattice
variable {F : Type} [Field F] [NumberField F]
variable {K : Type} [Field K] {Y : Var F} (y : Sp K ⟶ Y.X) {τ : F →+* K}
namespace GlobalTheory.TrueGeo.OfLattice
theorem _root_.solution (M : TrueGeo.Model Y) {B : LB M.X} (s : B.Sec) {i : (B.pull M.j).ι}
    (hi : below y ∈ (B.pull M.j).U i) :
    valAt y (fnOf _ (gen_mem hi) ((secPull s M.j).f i)) = valR (y ≫ M.j) (B.U (i PUnit.unit)) (s.f (i PUnit.unit)) :=
  (SmallSec.valAt_fnOf hi _ _).trans
    (Points.valR_appLE y M.j (pull_U B M.j i).le ((Points.le_preimage_iff _ _).2 hi) _)
end GlobalTheory.TrueGeo.OfLattice
