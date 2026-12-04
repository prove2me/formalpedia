-- Prove2me | solution 1 for GlobalTheory.RowPar.ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:24.183842+00:00
-- url     : https://prove2.me/submissions/5ed8b122-b4a5-41d5-8110-a6ecf45a3423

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
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_RowPar_isobaricRigid_of_jacquetShalika
import Theorems.hex_cc.hex_6d.Thm_GlobalTheory_RowPar_ties_of_record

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
variable {A} (S : ∀ μ j, Spec A (what₂.Mt μ j)) (T : ∀ μ, Spec A (what₂.Amb μ)) (c : what₂.Tup → ℕ → A.CG 1)
variable (B₀ : what₂.places.Pl → ValuationSubring ℂ)
  (κ : ∀ w, B₀ w →+* Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))
variable {S c}
namespace GlobalTheory.RowPar
theorem _root_.solution [IsTotallyComplex H.E] (hC : GlobalTheory.Published.ChebotarevDegreeOne) (hJ : GlobalTheory.Published.JacquetShalika)
    {e : ∀ a, A.CG a → GlobalTheory.CuspRep.CG H.E a} (he : ReadsCusp A e) (hG : GlobalTheory.GalOfCusp.Reading A)
    (hW : LocWIndep A) (hR : RedTie A B₀ κ) (hS : SpecTie S c) (X : NTypes A) :
    BcTie N A (fill S T c B₀ κ X) ∧ RbarTie N A (fill S T c B₀ κ X) ∧ MtParTie N A (fill S T c B₀ κ X) :=
  ties_of_record T B₀ κ hC (isobaricRigid_of_jacquetShalika hJ.1 he) hG hW hR hS X
end GlobalTheory.RowPar
