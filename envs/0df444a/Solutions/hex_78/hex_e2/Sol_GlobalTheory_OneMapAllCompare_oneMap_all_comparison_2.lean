-- Prove2me | solution 2 for GlobalTheory.OneMapAllCompare.oneMap_all_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:53.452588+00:00
-- url     : https://prove2.me/submissions/706e20f1-9842-404b-98e3-57c7263d5eee

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_e7.hex_37.Thm_GlobalTheory_OneMapAllCompare_placeGuard_iff
import Theorems.hex_37.hex_d7.Thm_GlobalTheory_OneMapAllCompare_rowR_iff
import Theorems.hex_3b.hex_8d.Thm_GlobalTheory_OneMapAllCompare_rowAll_iff
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_OneMapAllCompare_conclusions_iff
import Theorems.hex_24.hex_ae.Thm_GlobalTheory_OneMapAllCompare_oneMapAll_of_rowR
import Theorems.hex_18.hex_9f.Thm_GlobalTheory_OneMapAllCompare_statements_iff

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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapAllCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
variable (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ)
variable {T R κ v₀ O ph}
variable (T R κ v₀ O ph)
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution (F : Face D A) :
    (IotaEmbeddingColumns.PlaceGuard T R ↔ QGuard R ∧ TypeCoprime T R) ∧
    (∀ i hV, OneMapRowR T R κ v₀ O ph i ↔ OneMapRow0 T R κ v₀ O i ∧ (QGuard R → ∃ O' : OMDat T.toCore R i T0 id,
      Common κ v₀ O' (T.cE ((i : ℕ) + 1) T.toCore.σ₀) (ph i) ∧ O'.EquivAt (κ i) (T.cE ((i : ℕ) + 1) T.toCore.σ₀) ∧
        PhaseRational T R κ v₀ i hV (T.cE ((i : ℕ) + 1) T.toCore.σ₀) (ph i))) ∧
    (∀ i hV cc z, IotaEmbeddingColumns.RowAll T R κ v₀ i hV cc z ↔
      ∃ O' : OMDat T.toCore R i T0 id, Common κ v₀ O' cc z ∧ ∀ t, BAbs O'.c' (O'.B t)) ∧
    (∀ i hV, OMPins T R κ v₀ O i → PhaseTie T R κ v₀ O ph i → LevUnique T R i → (∀ t, ScalarExtends T R i t) →
      (OneMapRowR T R κ v₀ O ph i ↔ OneMapRow0 T R κ v₀ O i ∧
        (IotaEmbeddingColumns.PlaceGuard T R → IotaEmbeddingColumns.RowAll T R κ v₀ i hV (T.cE ((i : ℕ) + 1) T.toCore.σ₀) (ph i)))) ∧
    ((∀ i t, ScalarExtends T R i t) → (∀ i, OneMapRowR T R κ v₀ O ph i) → IotaEmbeddingColumns.OneMapAll T R κ v₀ F ph) ∧
    (IotaEmbeddingColumns.Ties T R κ v₀ F → IotaEmbeddingColumns.BaseNonzero T R v₀ → (∀ i, OMPins T R κ v₀ O i) → (∀ i, PhaseTie T R κ v₀ O ph i) →
      (∀ i, LevUnique T R i) → (∀ i t, ScalarExtends T R i t) →
      ((∀ i, OneMapRowR T R κ v₀ O ph i) ↔ (∀ i, OneMapRow0 T R κ v₀ O i) ∧ IotaEmbeddingColumns.OneMapAll T R κ v₀ F ph ∧
        (IotaEmbeddingColumns.PlaceGuard T R → IotaEmbeddingColumns.ConstTie T R κ v₀))) :=
  ⟨placeGuard_iff T R, rowR_iff T R κ v₀ O ph, rowAll_iff T R κ v₀, fun _ hV => conclusions_iff hV, oneMapAll_of_rowR F,
    statements_iff⟩
end GlobalTheory.OneMapAllCompare
