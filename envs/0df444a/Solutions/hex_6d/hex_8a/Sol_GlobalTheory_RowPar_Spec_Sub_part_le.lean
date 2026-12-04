-- Prove2me | solution 1 for GlobalTheory.RowPar.Spec.Sub.part_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:30:03.966783+00:00
-- url     : https://prove2.me/submissions/29692f30-1e6d-412c-9d36-cfe6cd7b931d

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
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at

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
variable (A)
variable {A}
open GlobalTheory.RowTie
variable (A)
variable {A}
variable (A)
open GlobalTheory.RowPar.Spec
variable {A} {M : Type} [AddCommGroup M] [Module ℂ M] (S S' : Spec A M)
variable {S S'}
namespace GlobalTheory.RowPar.Spec
namespace Sub
theorem _root_.solution (h : S.Sub S') (n : ℕ) (T : List (Formalism.BasicNotions.Part A.CG) → List (Formalism.BasicNotions.Part A.CG))
    (L : ∀ w, A.LP w) : S.part n T L ≤ S'.part n T L := by
  refine iSup₂_le fun P ⟨Sig, h1, h2⟩ => ?_
  obtain ⟨Q, e1, e2, e3⟩ := h.2 P
  refine e1 ▸ le_iSup₂_of_le (f := fun P (_ : P ∈ {P | ∃ Sig, (∀ w, isoLoc N A Sig w = L w) ∧ S'.IsBC n P (T Sig)}) =>
    S'.tp P) Q ⟨Sig, h1, ?_⟩ le_rfl
  unfold IsBC at h2 ⊢
  rwa [← e2, ← e3, ← h.1]
end Sub
end GlobalTheory.RowPar.Spec
