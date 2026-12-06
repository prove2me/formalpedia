-- Prove2me | solution 1 for GlobalTheory.BigNZ.I_update_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:26:10.643156+00:00
-- url     : https://prove2.me/submissions/34e0046e-658e-4f5c-8c3c-d2adf86c5beb

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_d6.hex_ac.Thm_GlobalTheory_BigNZ_Fam_acts
import Theorems.hex_6f.hex_8d.Thm_GlobalTheory_BigNZ_Fam_mem
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_e3.hex_22.Thm_GlobalTheory_BigNZ_I_eq_l
import Theorems.hex_1c.hex_ab.Thm_GlobalTheory_BigNZ_I_om
import Theorems.hex_9f.hex_5f.Thm_GlobalTheory_BigNZ_I_update_eq
import Theorems.hex_f7.hex_2c.Thm_GlobalTheory_PureFactor_exists_rest_factor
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
    {f φ} (hf : f ∈ G.M.Pol B.ψ B.emb) (h : Fam G.M φ) {v : Pl F} (hv : Rf.p v (φ v) ≠ 0)
    (h0 : G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = 0) {χ} (hχ : χ ∈ SB _) :
    G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (Function.update φ v χ)) = 0 := by
  have hG := hM.triple.geo.hM
  obtain ⟨r, -, er⟩ := GlobalTheory.PureFactor.exists_rest_factor v f φ (h.std hG)
  let TL : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] ((Fin a × Fin (a + a') → AF F) → ℂ) :=
    { toFun := fun χ => tens (evFin F v) χ r
      map_add' := fun _ _ => funext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_assoc _ _ _ }
  let K : Submodule ℂ ((Fin a × Fin (a + a') → Fv F v) → ℂ) := SB _ ⊓ ⨅ x, LinearMap.ker (l ∘ₗ om (1, x) ∘ₗ TL)
  have hK : ∀ χ ∈ SB (Fin a × Fin (a + a') → Fv F v),
      χ ∈ K ↔ G.M.I om (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (Function.update φ v χ)) = 0 := fun χ hχ => by
    simp only [K, Submodule.mem_inf, hχ, true_and, Submodule.mem_iInf, LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    refine forall_congr' fun x => ?_
    rw [I_eq_l hM.triple hl ((h.update v hχ).mem hG f), ← er]
    rfl
  have hN : ∀ χ ∈ SB (Fin a × Fin (a + a') → Fv F v), Rf.p v χ ∈ K.map (Rf.p v) ↔ χ ∈ K := fun χ hχ => by
    refine ⟨fun ⟨χ', h1, h2⟩ => ?_, fun h1 => ⟨χ, h1, rfl⟩⟩
    rw [hK χ hχ, ← I_update_eq hM hc hco hf h h1.1 hχ h2]
    exact (hK χ' h1.1).1 h1
  rcases hM.fin.irred v (K.map (Rf.p v)) (fun k _ χ₁ h1 χ₂ h2 ha hm => by
    rw [hN _ h1, hK _ h1] at hm
    rw [hN _ h2, hK _ h2, ← h.acts hG f h1 ha]
    funext x
    rw [I_om, hm]
    rfl) with e | e
  · have : Rf.p v (φ v) ∈ K.map (Rf.p v) := by
      rw [hN _ (h.1 v), hK _ (h.1 v), Function.update_eq_self]; exact h0
    rw [e] at this
    exact absurd this hv
  · rw [← hK _ hχ, ← hN _ hχ, e]; trivial
