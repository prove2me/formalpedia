-- Prove2me | solution 1 for PositivityTheory.ThK.IsLocRep.ev_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:08:08.057471+00:00
-- url     : https://prove2.me/submissions/fe9cc4eb-536a-43cf-9a6a-c7b469a4e029

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
namespace PositivityTheory.ThK
namespace IsLocRep
theorem _root_.solution (L : IsLocRep M ψ om v ω ρ) {m : ℕ} {Cy : Matrix (Fin d) (Fin m) (AE F E)} (hC : At (evFin F v) Cy)
    {l : Fn F n d v →ₗ[ℂ] ℂ} (hl : IsEvAt M ψ v Cy l) {p : UA σ W.J} (hp : p ∈ PAt σ W v Cy) :
    IsEvAt M ψ v Cy (l ∘ₗ ω (1, p)) := by
  have hat : ∀ z : Matrix (Fin n) (Fin m) (AE F E), At (evFin F v) (z * Cyᵀ) := fun z u hu => by
    rw [← Matrix.mul_smul, ← Matrix.transpose_smul, hC u hu, Matrix.transpose_zero, Matrix.mul_zero]
  obtain ⟨hp, t, ht⟩ := hp
  intro z φ hφ φ₁ h
  rw [(L.actsH _ (hat z) φ hφ φ₁).1 h, LinearMap.comp_apply, LinearMap.comp_apply,
    L.impl 1 (one_mem_UAt X v) p hp _ (hat z) φ hφ]
  have e : mat (1 : UA σ X.J) * (z * Cyᵀ) * (mat p)ᵀ = (z * tᵀ) * Cyᵀ := by
    have : mat (1 : UA σ X.J) = 1 := rfl
    rw [this, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, ht, Matrix.transpose_mul, Matrix.mul_assoc]
  have hs := L.pres 1 (one_mem_UAt X v) p hp φ hφ
  rw [e]
  exact hl _ _ hs _ ((L.actsH _ (hat _) _ hs _).2 rfl)
end IsLocRep
end PositivityTheory.ThK
