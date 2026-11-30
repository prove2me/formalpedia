-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.absSpace_eq_of_deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:13.405133+00:00
-- url     : https://prove2.me/submissions/b5fa3298-3969-46fc-be8d-603ca5d8f6e2

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowEqPowOfWeilDegreeEqSmoothStatement
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
import Theorems.hex_0e.hex_db.Thm_GlobalTheory_WeilDeligne_absSpace_of_neg
import Theorems.hex_1c.hex_3e.Thm_GlobalTheory_WeilDeligne_absSpace_pow
import Theorems.hex_32.hex_7f.Thm_GlobalTheory_T_exists_pow_eq_pow_of_weilDegree_eq_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E))
    (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : WDRep h V) (φ ψ : Weil h), deg φ = deg ψ →
    ∀ r : ℝ, absSpace (a.ρ φ) r = absSpace (a.ρ ψ) r := by
  intro E Ω _ _ _ _ _ A w h V _ _ _ a φ ψ hd r
  rcases lt_or_ge r 0 with hr | hr
  · rw [absSpace_of_neg _ hr, absSpace_of_neg _ hr]
  · obtain ⟨m, hm, he⟩ := GlobalTheory.T.exists_pow_eq_pow_of_weilDegree_eq_smooth E Ω A w h V a.ρ a.smooth φ ψ hd
    rw [← absSpace_pow (a.semisimple φ) hm hr, ← absSpace_pow (a.semisimple ψ) hm hr, he]
end GlobalTheory.WeilDeligne
