-- Prove2me | solution 1 for GlobalTheory.BesselChar.perp_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:15:38.904726+00:00
-- url     : https://prove2.me/submissions/b4f80316-3a96-4940-9ac0-fb152c9e06b1

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_67.hex_58.Thm_GlobalTheory_BesselChar_perp_fixed_gen
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselChar
theorem _root_.solution {ρ : ℕ} (e : Matrix (Fin B.rank) (Fin ρ) D.host.E) (g : GA D B)
    (hg : Formalism.L2.Theta.mt B g *ₘ e.map (incA D) = e.map (incA D)) :
    (perpMat B e).map (incA D) *ₘ Formalism.L2.Theta.mt B g = (perpMat B e).map (incA D) := by
  have h2 : (perpMat B e).map (incA D) = Formalism.UG.cT (cA D) (e.map (incA D)) *ₘ B.gram.map (incA D) := by
    rw [Matrix.map_mul, GlobalTheory.AutFunCounterexample.cT_map_gen]
  rw [h2]
  exact perp_fixed_gen (cA D) g.2 hg
end GlobalTheory.BesselChar
