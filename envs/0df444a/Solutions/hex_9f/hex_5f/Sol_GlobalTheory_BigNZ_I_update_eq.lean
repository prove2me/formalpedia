-- Prove2me | solution 1 for GlobalTheory.BigNZ.I_update_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:51.749615+00:00
-- url     : https://prove2.me/submissions/44f0a8ff-e749-41b9-a59e-99e5e09d2a41

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_7f.hex_e2.Thm_GlobalTheory_BigNZ_match_pure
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
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
theorem I_eq_of_p_eq (hM : IsMatched B G X om om' R Rf) (hc : OneConst B G X om om' R Rf) (hco : Coinv B G X om om' Rf)
    {f φ φ'} (hf : f ∈ G.M.Pol B.ψ B.emb) (h : Fam G.M φ) (h' : Fam G.M φ') (e : ∀ v, Rf.p v (φ v) = Rf.p v (φ' v)) :
    G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ') := by
  obtain ⟨c, hc, -⟩ := hc.2.1
  obtain ⟨f', hf', ef⟩ : R.p f ∈ (G.M'.Pol B.ψ B.emb).map R.p' := hM.real.quot'.onto ▸ Submodule.mem_top
  have H : ∀ v, ∃ χ ∈ SB (Fin a' × Fin (a + a') → Fv F v), Rf.p' v χ = Rf.p v (φ v) ∧
      (v ∉ X.T → φ v = G.M.vac v → χ = G.M'.vac v) := fun v => by
    by_cases hv : v ∉ X.T ∧ φ v = G.M.vac v
    · exact ⟨_, (hM.triple.geo.hM'.vac v).1, by rw [hv.2, (hM.fin.sph v hv.1).1], fun _ _ => rfl⟩
    · obtain ⟨χ, h1, h2⟩ : Rf.p v (φ v) ∈ (SB _).map (Rf.p' v) := hM.fin.onto' v ▸ Submodule.mem_top
      exact ⟨χ, h1, h2, fun h3 h4 => absurd ⟨h3, h4⟩ hv⟩
  choose χ h1 h2 h3 using H
  obtain ⟨χ₁, h4, h5⟩ := (hco.1 B.v₁ hM.triple.chars.good).2.2.1 B.τ₁ (Rf.p _ (φ B.v₁))
  have hχ : Fam G.M' (Function.update χ B.v₁ χ₁) :=
    Fam.update ⟨h1, (X.T.eventually_cofinite_notMem.and h.2).mono fun v hv => h3 v hv.1 hv.2⟩ _ h4.1
  have h6 : ∀ v, Rf.p v (φ v) = Rf.p' v (Function.update χ B.v₁ χ₁ v) := fun v => by
    by_cases hv : v = B.v₁
    · subst hv; rw [Function.update_self, h5]
    · rw [Function.update_of_ne hv, h2]
  have h7 : Function.update χ B.v₁ χ₁ B.v₁ ∈ G.M'.SoLoc B.ψ B.τ₁ := by rwa [Function.update_self]
  funext x
  rw [hc _ _ (match_pure hM.triple hf hf' h hχ h7 ef.symm h6) x,
    hc _ _ (match_pure hM.triple hf hf' h' hχ h7 ef.symm fun v => (e v).symm.trans (h6 v)) x]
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
    {f φ} (hf : f ∈ G.M.Pol B.ψ B.emb) (h : Fam G.M φ) {v : Pl F} {χ χ'} (hχ : χ ∈ SB _) (hχ' : χ' ∈ SB _)
    (e : Rf.p v χ = Rf.p v χ') : G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (Function.update φ v χ)) =
      G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (Function.update φ v χ')) := by
  exact I_eq_of_p_eq hM hc hco hf (h.update v hχ) (h.update v hχ') fun u => by
    by_cases hu : u = v
    · subst hu; rwa [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
