-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellChar.normLeviParSqrtModular_eq_relDeltaHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:08:19.355381+00:00
-- url     : https://prove2.me/submissions/4b35c823-6138-49cd-acba-c81eb0c42a08

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_c3.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RefinedBlockOrderCompat
import Theorems.hex_64.hex_5f.Thm_GlobalTheory_CompanionTheory_CellChar_relDeltaHalf_eq_one_of_integral
import Theorems.hex_97.hex_76.Thm_GlobalTheory_CompanionTheory_CellChar_normLeviParSqrtModular_diag
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_af.hex_37.Thm_GroundTheory_Automorphic_Parabolic_exists_diagPow_eq
import Theorems.hex_f4.hex_f3.Thm_GroundTheory_Automorphic_Parabolic_normLeviParSqrtModular_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellChar
open ValuativeRel GroundTheory.Automorphic.GLnLocal
namespace GlobalTheory.CompanionTheory.CellChar
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {α β' : Type} [Fintype α] [LinearOrder α] [Fintype β'] [LinearOrder β'] {N : ℕ} {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {c : α → β' → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] (e : (Σ i, m i) ≃ Fin N) (f : ∀ i, (Σ j, c i j) ≃ m i) (β δ : Fin N → ℕ) (hβ : ∀ x y, β x < β y ↔ blk e x < blk e y) (hδ : ∀ i j j' (t : c i j) (t' : c i j'), δ (e ⟨i, f i ⟨j, t⟩⟩) < δ (e ⟨i, f i ⟨j', t'⟩⟩) ↔ j < j') (hmem : ∀ x : Levi k m, x ∈ relParab k f ↔ leviEmb k e x ∈ blockUpper k N δ) (φ : Levi k m ≃* levi k N β) (hφ : ∀ g, ((φ g : levi k N β) : GL (Fin N) k) = leviEmb k e g) (x : Levi k m) (hx : x ∈ relParab k f) (h : ((φ x : levi k N β) : GL (Fin N) k) ∈ leviPar k N β δ), normLeviParSqrtModular k β δ ⟨_, h⟩ = ((relDeltaHalf k c (relProj k f ⟨x, hx⟩) : ℂˣ) : ℂ) := by
  intro k _ _ _ _ α β' _ _ _ _ N m _ _ c _ _ e f β δ hβ hδ hmem φ hφ x hx h
  have hinv : ∀ y : levi k N β, leviEmb k e (φ.symm y) = (y : GL (Fin N) k) := fun y => by
    rw [← hφ, φ.apply_symm_apply]
  let Θ : leviPar k N β δ →* relParab k f :=
    { toFun := fun l => ⟨φ.symm ⟨l.1, l.2.1⟩, (hmem _).2 (by rw [hinv]; exact l.2.2)⟩
      map_one' := Subtype.ext (map_one φ.symm)
      map_mul' := fun a b => Subtype.ext (map_mul φ.symm ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩) }
  let ψ : leviPar k N β δ →* ℂ :=
    (Units.coeHom ℂ).comp ((relDeltaHalf k c).comp ((relProj k f).comp Θ))
  obtain ⟨μ, hμ⟩ := GroundTheory.Automorphic.Parabolic.exists_diagPow_eq (F := k) (γ := β) (δ := δ) ⟨_, h⟩
  have e1 := hμ (normLeviParSqrtModular k β δ) fun l hl =>
    GroundTheory.Automorphic.Parabolic.normLeviParSqrtModular_eq_one hl
  have e2 := hμ ψ fun l hl => by
    show ((relDeltaHalf k c (relProj k f (Θ l)) : ℂˣ) : ℂ) = 1
    rw [show Θ l = ⟨(Θ l).1, (Θ l).2⟩ from rfl,
      relDeltaHalf_eq_one_of_integral k e f _ _ (by
        show leviEmb k e (φ.symm ⟨l.1, l.2.1⟩) ∈ _
        rw [hinv]
        exact hl)]
    rfl
  have e3 : ψ ⟨_, h⟩ = ((relDeltaHalf k c (relProj k f ⟨x, hx⟩) : ℂˣ) : ℂ) := by
    have h3 : Θ ⟨_, h⟩ = ⟨x, hx⟩ := Subtype.ext (φ.symm_apply_apply x)
    show ((relDeltaHalf k c (relProj k f (Θ ⟨_, h⟩)) : ℂˣ) : ℂ) = _
    rw [h3]
  rw [e1, ← e3, e2]
  exact normLeviParSqrtModular_diag k e f β δ hβ hδ _ (Θ _).2 μ (hinv _)
end GlobalTheory.CompanionTheory.CellChar
