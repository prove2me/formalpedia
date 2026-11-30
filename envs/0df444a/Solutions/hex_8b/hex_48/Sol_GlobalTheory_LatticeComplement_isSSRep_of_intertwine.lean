-- Prove2me | solution 1 for GlobalTheory.LatticeComplement.isSSRep_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:40:40.161636+00:00
-- url     : https://prove2.me/submissions/bea89fd0-b57b-4ab1-8170-c76f28ca0471

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeComplement
open Formalism.MainNotions.N Polynomial Matrix
variable {Γ : Type} [Group Γ]
open Polynomial Matrix
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.LatticeComplement
namespace _root_.GlobalTheory.LatticeComplement
theorem _root_.solution {k : Type} [Field k] {a b : ℕ} (ρ : Γ →* GL (Fin a) k)
    (ρ₁ : Γ →* GL (Fin b) k) (E : Matrix (Fin b) (Fin a) k) (P : Matrix (Fin a) (Fin b) k)
    (hEP : E * P = 1)
    (hint : ∀ g, ((ρ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) * P =
      P * ((ρ₁ g : GL (Fin b) k) : Matrix (Fin b) (Fin b) k))
    (hρ : _root_.Formalism.MainNotions.N.IsSSRep ρ) : _root_.Formalism.MainNotions.N.IsSSRep ρ₁ := by
  unfold _root_.Formalism.MainNotions.N.IsSSRep at hρ ⊢
  intro W hW
  unfold _root_.Formalism.MainNotions.N.IsInv at hW
  have hinj : ∀ v : Fin b → k, P *ᵥ v = 0 → v = 0 := fun v hv => by
    have h := congrArg (fun w => E *ᵥ w) hv
    simpa [Matrix.mulVec_mulVec, hEP] using h
  obtain ⟨U, hU, hc⟩ := hρ (W.map (Matrix.mulVecLin P)) (by
    unfold _root_.Formalism.MainNotions.N.IsInv
    rintro g _ ⟨w, hw, rfl⟩
    refine ⟨((ρ₁ g : GL (Fin b) k) : Matrix (Fin b) (Fin b) k) *ᵥ w, hW g w hw, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hint g])
  unfold _root_.Formalism.MainNotions.N.IsInv at hU
  refine ⟨U.comap (Matrix.mulVecLin P), ?_, ?_⟩
  · unfold _root_.Formalism.MainNotions.N.IsInv
    intro g v hv
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hint g, ← Matrix.mulVec_mulVec]
    exact hU g _ hv
  · constructor
    · rw [Submodule.disjoint_def]
      intro v hvW hvU
      apply hinj
      have h1 : Matrix.mulVecLin P v ∈ W.map (Matrix.mulVecLin P) := Submodule.mem_map_of_mem hvW
      exact (Submodule.disjoint_def.mp hc.disjoint) _ h1 hvU
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : Matrix.mulVecLin P v ∈ W.map (Matrix.mulVecLin P) ⊔ U := by
        rw [hc.codisjoint.eq_top]; exact Submodule.mem_top
      obtain ⟨y, hy, u, hu, hyu⟩ := Submodule.mem_sup.mp hv
      obtain ⟨w, hw, rfl⟩ := hy
      have hsplit : v = w + (v - w) := by abel
      rw [hsplit]
      refine Submodule.add_mem_sup hw ?_
      rw [Submodule.mem_comap, map_sub, ← hyu]
      simpa using hu
end _root_.GlobalTheory.LatticeComplement
end GlobalTheory.LatticeComplement
