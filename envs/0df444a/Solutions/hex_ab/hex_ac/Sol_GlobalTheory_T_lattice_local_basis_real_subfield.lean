-- Prove2me | solution 1 for GlobalTheory.T.lattice_local_basis_real_subfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:04.168362+00:00
-- url     : https://prove2.me/submissions/fd03ef50-1cb1-4763-b1fb-b0af60a2a325

import Mathlib
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfield
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLocalBasisRealSubfieldStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e8.hex_5a.Thm_GlobalTheory_FrameDual_gram_integral_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), SelfDualLat G Λ → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (P : GL (Fin r) E), (∀ j, ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ (algebraMap (maximalRealSubfield E) E s • fun i => (P : Matrix (Fin r) (Fin r) E) i j) ∈ Λ) → (∀ x ∈ Λ, ∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ algebraMap (maximalRealSubfield E) E s • ((P⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ x ∈ GlobalTheory.AdelicU.stdLattice E r) → ∀ (i j : Fin r), (∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (maximalRealSubfield E) E s * (Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) (P : Matrix (Fin r) (Fin r) E) * Gᵀ * (P : Matrix (Fin r) (Fin r) E)) i j)) ∧ (∃ s : 𝓞 (maximalRealSubfield E), s ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (maximalRealSubfield E) E s * (Formalism.UG.cT ((IsCMField.complexConj E).toAlgHom : E →+* E) (P : Matrix (Fin r) (Fin r) E) * Gᵀ * (P : Matrix (Fin r) (Fin r) E))⁻¹ i j)) := by
  first | exact @GlobalTheory.FrameDual.gram_integral_at | exact GlobalTheory.FrameDual.gram_integral_at | (intros; apply GlobalTheory.FrameDual.gram_integral_at <;> assumption)
end _root_.GlobalTheory.T
