-- Prove2me | solution 1 for GlobalTheory.AdmChars.dec_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:41:16.837024+00:00
-- url     : https://prove2.me/submissions/c25f2eb2-a9ab-4837-a60f-5a8aacec238c

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_a2.hex_55.Thm_GlobalTheory_TameQuot_closure_frob_sup_Ine
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace GlobalTheory.AdmChars
theorem _root_.solution {B : Type} [Group B] {φ : G E Ω →* B} (ho : IsOpen (φ.ker : Set (G E Ω)))
    {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω} (hA : IsPlaceOver A v)
    (hI : ∀ σ ∈ Ine (F := E) A, φ σ = 1) (hF : ∀ σ, IsFrob A (normV v) σ → φ σ = 1) :
    ∀ σ ∈ Dec (F := E) A, φ σ = 1 := fun σ hσ => by
  obtain ⟨τ, hτ⟩ := exists_isFrob hA
  have h := GlobalTheory.TameQuot.closure_frob_sup_Ine E Ω A v hA ⟨τ, hτ.1⟩ hτ
  have h2 := Subgroup.topologicalClosure_minimal _ (t := φ.ker.subgroupOf (Dec (F := E) A))
    (sup_le ((Subgroup.zpowers_le (g := (⟨τ, hτ.1⟩ : Dec (F := E) A))).2 (Subgroup.mem_subgroupOf.2 (hF τ hτ)))
      (fun g (hg : g ∈ (Ine (F := E) A).subgroupOf (Dec (F := E) A)) => hI g.1 hg))
    ((φ.ker.isClosed_of_isOpen ho).preimage continuous_subtype_val)
  rw [h] at h2
  exact h2 (Subgroup.mem_top (⟨σ, hσ⟩ : Dec (F := E) A))
end GlobalTheory.AdmChars
