-- Prove2me | solution 1 for GlobalTheory.BigNZ.I_zero_of_finPart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:51.349369+00:00
-- url     : https://prove2.me/submissions/d520dc91-c287-4d58-929a-3b168bf9d033

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_47.hex_ad.Thm_GlobalTheory_BigNZ_I_update_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.BigNZ
section Generic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
end Pair
end Generic
end GlobalTheory.BigNZ
end
end
section
noncomputable section
namespace GlobalTheory.BigNZ
section Generic
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
end Pair
end Generic
end GlobalTheory.BigNZ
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
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
theorem solution (hM : IsMatched B G X om om' R Rf) (hc : OneConst B G X om om' R Rf) (hco : Coinv B G X om om' Rf)
    {l : ((Fin a × Fin (a + a') → AF F) → ℂ) →ₗ[ℂ] ℂ} (hl : ∀ Φ ∈ schA F _, l Φ = G.M.I om Φ 1)
    {f} (hf : f ∈ G.M.Pol B.ψ B.emb) (h0 : ∀ φ, IsFinPart G.M X.T φ → G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = 0)
    (S : Finset (Pl F)) : ∀ φ, IsFinPart G.M (X.T ∪ S) φ → G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert v S _ ih =>
    intro φ hφ
    by_cases hv : v ∈ X.T
    · refine ih φ ⟨hφ.1, fun u hu => hφ.2 u fun h => hu ?_⟩
      simp only [Finset.mem_union, Finset.mem_insert] at h ⊢
      rcases h with h | rfl | h
      exacts [Or.inl h, Or.inl hv, Or.inr h]
    have hvac := (hM.triple.geo.hM.vac v).1
    have h1 : IsFinPart G.M (X.T ∪ S) (Function.update φ v (G.M.vac v)) := ⟨(hφ.fam.update v hvac).1, fun u hu => by
      by_cases e : u = v
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne e]
        refine hφ.2 u fun h => hu ?_
        simp only [Finset.mem_union, Finset.mem_insert] at h ⊢
        tauto⟩
    have := I_update_zero hM hc hco hl hf h1.fam (v := v) (by rw [Function.update_self]; exact (hM.fin.sph v hv).2)
      (ih _ h1) (hφ.1 v)
    rwa [Function.update_idem, Function.update_eq_self] at this
