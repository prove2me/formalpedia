-- Prove2me | solution 2 for GlobalTheory.WeightRealExt.polyMat_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:45:47.608398+00:00
-- url     : https://prove2.me/submissions/eb8bf3c6-ea6d-4658-ab89-e7ee9fb6b5cb

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_c3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryAutFormEqZeroOfFinitePoints
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Theorems.hex_c5.hex_15.Thm_GlobalTheory_CuspRep_coord_algebraMap
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Matrix Pointwise
open GlobalTheory GlobalTheory.WeightRealExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.WeightRealExt
theorem _root_.solution {ι : Type} (P : ι → ι → MvPolynomial ((E →+* ℂ) × Fin n × Fin n) ℂ) (γ : UA E n)
    (γ₀ : GL (Fin n) E) (h : γ.1 = ratGL E n γ₀) :
    polyMat P γ = fun i j =>
      MvPolynomial.eval (fun p => p.1 ((γ₀ : Matrix (Fin n) (Fin n) E) p.2.1 p.2.2)) (P i j) := by
  funext i j
  unfold polyMat
  congr 2
  funext p
  rw [← coord_algebraMap p.1]
  congr 1
  change pInf E ((γ.1 : Matrix (Fin n) (Fin n) (Ad E)) p.2.1 p.2.2) = _
  rw [h]
  rfl
end GlobalTheory.WeightRealExt
