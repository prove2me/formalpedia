-- Prove2me | solution 1 for Formalism.L2.DIV.lc_liftOw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:55:01.493245+00:00
-- url     : https://prove2.me/submissions/b357d182-77cb-48b7-8739-03374cfc0163

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_3c.hex_29.Thm_Formalism_L2_DIV_mem_localized_one_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (g : GL (Fin n) K)
    (h : ∀ a b, (g : Matrix (Fin n) (Fin n) K) a b ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K))
    (h' : ∀ a b, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) :
    ∃ u : GL (Fin n) (Ow w), (u : Matrix (Fin n) (Fin n) (Ow w)).map (algebraMap (Ow w) K) =
      (g : Matrix (Fin n) (Fin n) K) := by
  choose U hU using fun a b => (mem_localized_one_iff w _).1 (h a b)
  choose U' hU' using fun a b => (mem_localized_one_iff w _).1 (h' a b)
  have e1 : (Matrix.of U).map (algebraMap (Ow w) K) = (g : Matrix (Fin n) (Fin n) K) := by
    ext a b
    exact hU a b
  have e2 : (Matrix.of U').map (algebraMap (Ow w) K) = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    ext a b
    exact hU' a b
  have hinj : Function.Injective fun A : Matrix (Fin n) (Fin n) (Ow w) => A.map (algebraMap (Ow w) K) :=
    Matrix.map_injective (algebraMap_ow_injective w)
  refine ⟨⟨Matrix.of U, Matrix.of U', hinj ?_, hinj ?_⟩, e1⟩
  · show (Matrix.of U * Matrix.of U').map (algebraMap (Ow w) K) = (1 : Matrix (Fin n) (Fin n) (Ow w)).map _
    rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  · show (Matrix.of U' * Matrix.of U).map (algebraMap (Ow w) K) = (1 : Matrix (Fin n) (Fin n) (Ow w)).map _
    rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
end Formalism.L2.DIV
