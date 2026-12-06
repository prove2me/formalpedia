-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_VBAff_cochainEquiv___fb43ea21cdbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:01:41.310845+00:00
-- url     : https://prove2.me/submissions/1a6983b8-b9ab-4e79-bfba-92d7d801e539

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_92.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_AffineVanishing
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_e7.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishes
import Theorems.hex_72.hex_0c.Thm_GlobalTheory_CompanionTheory_VBAff_coord_secRes
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBAff
open GroundTheory.Arith.SchemeCoh
attribute [local instance] VB.fin
variable {O : Type} [CommRing O] {X : Scheme.{0}} {str : ∀ W : X.Opens, O →+* Γ(X, W)}
  {ι : Type} {U : ι → X.Opens} {K : Cos.{1} O} (V : VB str U K)
namespace GlobalTheory.CompanionTheory.VBAff
theorem _root_.solution (n : ℕ) (j : Fin (n + 2)) (x : K.X n) (i : Fin (n + 2) → ι) :
    cochainEquiv V (n + 1) (K.δ n j x) i =
      res (modulesAb (toMod U V.κ V.g)).obj (inter_le_comp U i j.succAbove)
        (cochainEquiv V n x (i ∘ j.succAbove)) := by
  refine sec_ext_coord (isCoc V) (inter_le' i (j.succAbove 0)) fun k => ?_
  change coord _ (secOf V (n + 1) (K.δ n j x) i) k =
    coord _ (secRes U V.κ V.g (inter_le_comp U i j.succAbove) (secOf V n x (i ∘ j.succAbove))) k
  rw [coord_secOf, V.e_δ n 0 j x i k, rs_rs]
  have := coord_secRes (inter_le' (i ∘ j.succAbove) 0) (inter_le_comp U i j.succAbove)
    (secOf V n x (i ∘ j.succAbove)) k
  refine Eq.trans ?_ this.symm
  rw [coord_secOf, rs_rs]
end GlobalTheory.CompanionTheory.VBAff
