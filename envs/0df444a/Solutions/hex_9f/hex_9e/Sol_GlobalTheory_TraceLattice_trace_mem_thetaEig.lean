-- Prove2me | solution 1 for GlobalTheory.TraceLattice.trace_mem_thetaEig
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:01:42.4316+00:00
-- url     : https://prove2.me/submissions/14b7de93-b563-4114-9a6a-075b12417225

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_d9.hex_a7.Thm_GlobalTheory_TraceLattice_IsSeries_mem_sh
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_TraceLattice_exists_isSeries
import Theorems.hex_5f.hex_af.Thm_GlobalTheory_TraceLattice_exists_rightMul
import Theorems.hex_d2.hex_6b.Thm_GlobalTheory_TraceLattice_mv_series
import Theorems.hex_14.hex_d1.Thm_GlobalTheory_TraceLattice_spanK_spanIn_le
import Theorems.hex_6d.hex_71.Thm_GlobalTheory_TraceLattice_sum_eq_trace_cusp
import Theorems.hex_49.hex_3d.Thm_GlobalTheory_WeightOnDatum_weight_on_datum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
section Rec
variable {K : Type} [Field K] [NumberField K] (eO : 𝓞 K ≃+* D.what₂.O)
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] [∀ j, Algebra (𝓞 K) (R j)]
  [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
omit [NumberField K] [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)]
end Rec
end Formalism.L2.Pj
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Forms
variable {T : Full D} {h : LawsP T.toTop} {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K]
  [Algebra (recB h.toLawsCore).KO K] {n : ℕ}
  {z : (Fin n → K) ≃ₗ[K] K ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp j w} {P : Type} [Group P]
  {ρ : Representation K P (Fin n → K)} {U : Subgroup P} [Fintype U] {ψ : P → 𝓞 K}
  {ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l)}
  {act : P → (recB h.toLawsCore).Cusp j w → (recB h.toLawsCore).Cusp j w}
theorem trace_gen_mem (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hn : w.n = D.R.nV)
    (hρ : ∀ g F, ρ g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ act g F)) (hact : IsLevAct T.toTop h j w ℓ act)
    (hdet : ∀ u ∈ U, DetOne (ℓ u)) (hc : ∀ f ∈ T.toTop.sh j w, f ∈ cutR T.C j w)
    (F : (recB h.toLawsCore).Cusp j w) (hF : (F.1 : T.R j) ∈ T.toTop.sh j w) :
    trace ρ U ψ (z.symm (1 ⊗ₜ F)) ∈ thetaEig h j w z U ψ ℓ := by
  obtain ⟨hs, Λ, N, x₀, Q, h1, h2, h3, h4, h5, h6, h7⟩ := hF
  have hG : GoodDatum T.toTop j w Λ N Q := ⟨h1, h2, h3, h4, h6⟩
  choose x hx ax using fun u : U => exists_rightMul (ℓ u) h5
  choose f hf using fun u : U => exists_isSeries hT.sh hj hG (ax u)
  let f' : U → (recB h.toLawsCore).Cusp j w := fun u => ⟨f u, hc _ ((hf u).mem_sh hG)⟩
  rw [← sum_eq_trace_cusp ψ hρ (f := f') fun u => Subtype.ext ((hact _ _).trans
    (mv_series T hT hj hxi (hn ▸ Nat.le_add_right _ _) (hdet _ u.2) hG (hx u) (hf u) ⟨h5, hs, h7⟩))]
  exact Submodule.subset_span ⟨f', ⟨Λ, N, x₀, Q, x, h1, h2, h3, h4, by simpa [hn] using h5, h6,
    fun u => ⟨hx u, by simpa [hn] using ax u, (hf u).2.2⟩⟩, rfl⟩
end Forms
end GlobalTheory.TraceLattice
end
end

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
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Full D} {h : LawsP T.toTop} {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K]
  [Algebra (recB h.toLawsCore).KO K] {n : ℕ}
  {z : (Fin n → K) ≃ₗ[K] K ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp j w} {P : Type} [Group P]
  {ρ : Representation K P (Fin n → K)} {U : Subgroup P} [Fintype U] {ψ : P → 𝓞 K}
  {ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l)}
  {act : P → (recB h.toLawsCore).Cusp j w → (recB h.toLawsCore).Cusp j w}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
theorem solution (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hn : w.n = D.R.nV)
    (hl : w.LastPos) (hρ : ∀ g F, ρ g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ act g F)) (hact : IsLevAct T.toTop h j w ℓ act)
    (hdet : ∀ u ∈ U, DetOne (ℓ u)) {y : Fin n → K} (hy : y ∈ spanK z ((recPJ h j hj).shortTh w : Set _)) :
    trace ρ U ψ y ∈ thetaEig h j w z U ψ ℓ := by
  have hl' := ((GlobalTheory.WeightOnDatum.weight_on_datum D T.toCore h.pins j hj w).2.2.1 hl).1
  have hc : ∀ f ∈ T.toTop.sh j w, f ∈ cutR T.C j w := fun f hf => by
    rw [cutR_eq T.C hj]
    exact hT.sh.shCusp j hj _ _ (dom_wtA w) hl' (dom_wtA w) hl' hf
  letI : Algebra T.Q.c.F K := ‹Algebra (recB h.toLawsCore).KO K›
  exact spanK_spanIn_le T.C j w z hc
    (M := (thetaEig h j w z U ψ ℓ).comap ((trace ρ U ψ).restrictScalars (𝓞 K)))
    (fun F hF => trace_gen_mem hT hj hxi hn hρ hact hdet hc F hF) hy
