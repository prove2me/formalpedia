-- Prove2me | solution 1 for GlobalTheory.T.local_unitary_conjugate_transpose_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:05.211628+00:00
-- url     : https://prove2.me/submissions/879b801f-823c-4683-96f5-45a8aea94c3a

import Mathlib
import Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_66.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJStatement
import Theorems.hex_39.hex_c3.Thm_GlobalTheory_TamOne_card_quot_congRel_eq_card_suMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (h : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)), Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)) (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ * (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) = 1 → (∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) Λ v ↔ ∀ i, (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i ∈ intLoc (maximalRealSubfield E) E v) → (∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) (extIdeal v • Λ) v ↔ ∀ i, ∃ t ∈ (extIdeal v).map (intLocIncl (E := E) v), ((t : intLoc (maximalRealSubfield E) E v) : Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) = (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i) → ∀ ρ : intLoc (maximalRealSubfield E) E v →+* 𝓞 E ⧸ extIdeal v, (∀ z, ρ z = 0 ↔ z ∈ (extIdeal v).map (intLocIncl v)) → (∀ z, ρ (intLocConj v z) = resConj v (ρ z)) → (∀ g ∈ suMat (𝓞 E ⧸ extIdeal v) (resConj v) r, ∃ g' ∈ suMat (intLoc (maximalRealSubfield E) E v) (intLocConj v) r, g'.map ρ = g) → Nat.card (Quot (congRel (cj E) Gᵀ Λ v (extIdeal v))) = Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) := by
  first | exact @GlobalTheory.TamOne.card_quot_congRel_eq_card_suMat | exact GlobalTheory.TamOne.card_quot_congRel_eq_card_suMat | (intros; apply GlobalTheory.TamOne.card_quot_congRel_eq_card_suMat <;> assumption)
end _root_.GlobalTheory.T
