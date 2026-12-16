-- Prove2me | solution 1 for GlobalTheory.Poinc.TraitRam.finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:34.75674+00:00
-- url     : https://prove2.me/submissions/5bfd0423-fab9-4e71-baa9-4b85e8eb4ada

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitLatticesIsoFormsProportionalRamificationStatement
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelSmoothOfRelativeDimensionCharZero
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_03.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZEqMul
import Theorems.hex_0a.hex_83.Thm_GlobalTheory_Poinc_TraitRam_dim_eq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_5b.hex_aa.Thm_GlobalTheory_PelCoordPull_dim_eq
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_62.hex_b5.Thm_GlobalTheory_TateUnif_rank_add_dim
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_c0.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TraitRam
variable {g n : ℕ} {o : Type} [CommRing o] {ζ : o} {F : SFam g n ζ}
namespace GlobalTheory.Poinc.TraitRam
theorem _root_.solution (hn : 2 ≤ n) (hζ : IsUnit ζ) (T : Trait F) : Module.finrank ℤ T.D.toPre.X ≤ g := by
  have hR : AdmBase T.V (maximalIdeal T.V) := ⟨inferInstance, inferInstance, inferInstance, T.complete⟩
  have h := GlobalTheory.TateUnif.rank_add_dim hR T.semi T.U
  have e := dim_eq hn hζ T
  omega
end GlobalTheory.Poinc.TraitRam
