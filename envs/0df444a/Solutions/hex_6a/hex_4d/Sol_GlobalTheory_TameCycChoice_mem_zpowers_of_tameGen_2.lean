-- Prove2me | solution 2 for GlobalTheory.TameCycChoice.mem_zpowers_of_tameGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:00.566513+00:00
-- url     : https://prove2.me/submissions/a9655b84-d239-4509-9611-cbfbf4f62a01

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory GlobalTheory.TameCycChoice
namespace GlobalTheory.TameCycChoice
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (B : ValuationSubring Ω) {Γ : Type} [Group Γ] (ψ : G E Ω →* Γ) (ho : IsOpen (ψ.ker : Set (G E Ω)))
    (hw : ∀ σ : G E Ω, (∀ y : Ω, y ≠ 0 → B.valuation (σ y / y - 1) < 1) → ψ σ = 1)
    {γ : G E Ω} (hγ : TameGenAt B γ) (σ : G E Ω) (hσ : σ ∈ Ine (F := E) B) :
    ψ σ ∈ Subgroup.zpowers (ψ γ) := by
  let K : Subgroup (G E Ω) := (Subgroup.zpowers (ψ γ)).comap ψ
  have hK : IsOpen (K : Set (G E Ω)) := Subgroup.isOpen_mono (H₁ := ψ.ker)
    (fun g hg => by rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hg]; exact one_mem _) ho
  refine closure_minimal (t := (K : Set (G E Ω))) ?_ (K.isClosed_of_isOpen hK) (hγ.2 hσ)
  refine (Subgroup.closure_le K).2 ?_
  rintro g (rfl | hg)
  · exact Subgroup.mem_zpowers _
  · change ψ g ∈ Subgroup.zpowers _
    rw [hw g hg]; exact one_mem _
end GlobalTheory.TameCycChoice
