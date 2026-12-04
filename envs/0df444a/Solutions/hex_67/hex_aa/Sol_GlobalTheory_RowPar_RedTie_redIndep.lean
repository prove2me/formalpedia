-- Prove2me | solution 1 for GlobalTheory.RowPar.RedTie.redIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:58.336914+00:00
-- url     : https://prove2.me/submissions/cf1d7df5-9c18-4266-aeec-d743c2ee83d8

import Mathlib
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5d.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TrivialOnInertiaOfUnr_d5f82434e8467b70
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowPar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Filter
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
variable (A : NAut N)
variable {A}
variable (A) (B₀ : what₂.places.Pl → ValuationSubring ℂ)
  (κ : ∀ w, B₀ w →+* Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))
variable {A B₀ κ}
namespace GlobalTheory.RowPar
namespace RedTie
theorem _root_.solution (h : RedTie A B₀ κ) : RedIndep A := by
  rintro _ i i' rfl h' x x' e
  have key : ∀ w i (hi : N.w i = w) (x : N.O i), ∃ h : iotaO N A i x ∈ B₀ w, κ w ⟨_, h⟩ = redAt A i hi x := by
    rintro _ i rfl x
    exact h i x
  obtain ⟨a, b⟩ := key _ i rfl x
  obtain ⟨a', b'⟩ := key _ i' h' x'
  rw [← b, ← b']
  exact congrArg _ (Subtype.ext e)
end RedTie
end GlobalTheory.RowPar
