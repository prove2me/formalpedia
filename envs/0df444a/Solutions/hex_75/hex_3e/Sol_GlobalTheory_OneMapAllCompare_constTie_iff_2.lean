-- Prove2me | solution 2 for GlobalTheory.OneMapAllCompare.constTie_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:51:01.68894+00:00
-- url     : https://prove2.me/submissions/cdc9d095-5e26-402e-85c9-550003f7b94a

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_01.hex_cd.Thm_GlobalTheory_OneMapAllCompare_rowAt_iff_common
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution (hS : ∀ i t, ScalarExtends T R i t) :
    IotaEmbeddingColumns.ConstTie T R κ v₀ ↔ ∀ i : Fin D.R.m, (∃ cc z, ∃ O' : OMDat T.toCore R i T0 id, Common κ v₀ O' cc z) →
      ∃ z, ∃ O' : OMDat T.toCore R i T0 id, Common κ v₀ O' (T.cE ((i : ℕ) + 1) T.toCore.σ₀) z := by
  haveI : Nonempty T0 := ⟨A.μ0⟩
  have e := fun i hV cc z => rowAt_iff_common T R κ v₀ i hV (id : T0 → T0) (hS i) cc z
  constructor
  · rintro h i ⟨cc, z, O', h'⟩
    exact (h i O'.hV ⟨cc, z, (e i O'.hV cc z).2 ⟨O', h'⟩⟩).imp fun z' hz => (e i O'.hV _ z').1 hz
  · rintro h i hV ⟨cc, z, h'⟩
    exact (h i ⟨cc, z, (e i hV cc z).1 h'⟩).imp fun z' hz => (e i hV _ z').2 hz
end GlobalTheory.OneMapAllCompare
