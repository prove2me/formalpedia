-- Prove2me | solution 1 for GlobalTheory.EmbHeight.eventually_normFin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:53.781957+00:00
-- url     : https://prove2.me/submissions/13e8110f-199b-476b-9988-635600bcbd76

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_AdelicU_eventually_absFin_le_one
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
omit [DecidableEq m] [DecidableEq n]
namespace GlobalTheory.EmbHeight
theorem _root_.solution (y : Matrix m n (AF F ⊗[F] E)) :
    ∀ᶠ v in Filter.cofinite, normFin F v (y.map (compFin F E v)) ≤ 1 := by
  have hall : ∀ᶠ v in Filter.cofinite, ∀ p : m × n, absFin F v (compFin F E v (y p.1 p.2)) ≤ 1 :=
    Filter.eventually_all.2 fun p => eventually_absFin_le_one F (y p.1 p.2)
  filter_upwards [hall] with v hv
  rw [normFin_le_iff]
  intro i j
  exact hv (i, j)
end GlobalTheory.EmbHeight
