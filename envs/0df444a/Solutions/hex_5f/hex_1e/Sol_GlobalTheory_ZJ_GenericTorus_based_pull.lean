-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericTorus.based_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:08.836769+00:00
-- url     : https://prove2.me/submissions/b4ff37a3-598b-4ea5-ada9-34dd80f74263

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
variable {S S' : Scheme.{0}} (t : S' ⟶ S)
variable {G : Over S} [GrpObj G] [IsAffineHom (pullback.fst G.hom t)] {C : Charts G.left} {d : ℕ}
  {a : {i // C.wt i = C.c₀}} {j : Fin d → C.I}
namespace GlobalTheory.ZJ.GenericTorus
theorem _root_.solution {c : Fin d → C.Cl} (hb : C.Based c a j) :
    Charts.Based (H := (Over.pullback t).obj G) (C.pull (pullback.fst G.hom t)) c a j := by
  have key : ∀ V : G.left.Opens, ⊤ ≤ eSec G ⁻¹ᵁ V →
      ⊤ ≤ eSec ((Over.pullback t).obj G) ⁻¹ᵁ pullback.fst G.hom t ⁻¹ᵁ V := by
    intro V h
    change ⊤ ≤ (eSec ((Over.pullback t).obj G) ≫ pullback.fst G.hom t) ⁻¹ᵁ V
    rw [eSec_fst]
    exact fun x _ => h (Set.mem_univ _)
  refine ⟨key _ hb.1, fun n => ⟨(hb.2 n).1, ?_⟩⟩
  have := key _ (hb.2 n).2
  rwa [Scheme.preimage_basicOpen] at this
end GlobalTheory.ZJ.GenericTorus
