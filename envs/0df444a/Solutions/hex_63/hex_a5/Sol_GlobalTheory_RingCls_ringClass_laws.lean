-- Prove2me | solution 1 for GlobalTheory.RingCls.ringClass_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:24.93747+00:00
-- url     : https://prove2.me/submissions/9139e411-9dbb-4354-9e80-47340dda1f88

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_88.hex_a7.Thm_GlobalTheory_RingCls_art_surjective
import Theorems.hex_03.hex_38.Thm_GlobalTheory_RingCls_art_anti
import Theorems.hex_cb.hex_bd.Thm_GlobalTheory_RingCls_art_unram
import Theorems.hex_77.hex_35.Thm_GlobalTheory_RingCls_art_universal
import Theorems.hex_92.hex_be.Thm_GlobalTheory_RingCls_res_comp_art
import Theorems.hex_11.hex_dc.Thm_GlobalTheory_RingCls_finiteIndex_ringKer
import Theorems.hex_57.hex_b8.Thm_GlobalTheory_RingCls_finite_ringClass
import Theorems.hex_fe.hex_b0.Thm_GlobalTheory_RingCls_isOpen_ker_art
import Theorems.hex_4f.hex_20.Thm_GlobalTheory_RingCls_pow_eq_one
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
namespace GlobalTheory.RingCls
theorem _root_.solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) (E Ω : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (c : Ω ≃+* Ω) (l : ℕ) (hl : l.Prime) :
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), Finite (RingClass c l Q)) ∧
    (∀ (Q : Finset (HeightOneSpectrum (𝓞 E))) (x : RingClass c l Q), ∃ n : ℕ, x ^ (l ^ n) = 1) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), Function.Surjective (art c l Q)) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), IsOpen ((art c l Q).ker : Set (G E Ω))) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), AntiHom c (art c l Q)) ∧
    (∀ (Q : Finset (HeightOneSpectrum (𝓞 E))) v, v ∉ Q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∀ σ ∈ Ine (F := E) A, art c l Q σ = 1) ∧
    (∀ Q : Finset (HeightOneSpectrum (𝓞 E)), (∀ v ∈ Q, v ∉ placesOver E l) → ∀ (B : Type) [CommGroup B] [Finite B],
      (∀ x : B, ∃ n : ℕ, x ^ (l ^ n) = 1) → ∀ φ : G E Ω →* B, IsOpen (φ.ker : Set (G E Ω)) → AntiHom c φ →
      (∀ v, v ∉ Q → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, φ σ = 1) →
      ∃ f : RingClass c l Q →* B, f.comp (art c l Q) = φ) ∧
    ∀ (Q Q' : Finset (HeightOneSpectrum (𝓞 E))) (h : Q' ⊆ Q), (res c l Q Q' h).comp (art c l Q) = art c l Q' := by
  obtain ⟨a, ha⟩ := hA E Ω
  have := fun Q : Finset (HeightOneSpectrum (𝓞 E)) => finiteIndex_ringKer c l Q ha hl
  exact ⟨fun Q => finite_ringClass c l Q, fun Q => pow_eq_one c l Q, art_surjective c l, fun Q => isOpen_ker_art c l Q,
    art_anti c l, fun Q v hv => art_unram c l Q (Or.inl hv), fun Q hQ B _ _ => art_universal c l Q hQ B,
    res_comp_art c l⟩
end GlobalTheory.RingCls
