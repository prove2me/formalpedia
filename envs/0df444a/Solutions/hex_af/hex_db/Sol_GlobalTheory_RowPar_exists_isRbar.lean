-- Prove2me | solution 1 for GlobalTheory.RowPar.exists_isRbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:20.911978+00:00
-- url     : https://prove2.me/submissions/a33461f1-1db8-4693-9757-5a0a476ecf26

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
import Theorems.hex_88.hex_f0.Thm_GlobalTheory_RowPar_continuous_redAt
import Theorems.hex_67.hex_0a.Thm_GlobalTheory_RowPar_exists_isRbar_of_lattice
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
theorem _root_.solution (h : RedTie A B₀ κ) {i : N.Loc} {σ : what₂.FT} {Sig : List (Formalism.BasicNotions.Part A.CG)}
    {ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)} (h1 : HasParamW N A i σ Sig) (h2 : IsRepOfSig N A i Sig ρ) :
    ∃ r, IsRbar A B₀ κ σ (N.w i) r ∧ ∀ g, (r g : Matrix (Fin R.r) (Fin R.r) _).charpoly =
      (ρ g : Matrix (Fin R.r) (Fin R.r) (N.O i)).charpoly.map (redAt A i rfl) := by
  obtain ⟨φ, e1, e2⟩ : ∃ φ : N.O i →+* B₀ (N.w i),
      (B₀ (N.w i)).subtype.comp φ = iotaO N A i ∧ (κ (N.w i)).comp φ = redAt A i rfl :=
    ⟨(iotaO N A i).codRestrict (B₀ (N.w i)) fun x => (h i x).1, RingHom.ext fun _ => rfl,
      RingHom.ext fun x => (h i x).2⟩
  rw [← e2]
  refine exists_isRbar_of_lattice h1 φ ρ ?_ (h2.2.2.mono fun v e _ => e1.symm ▸ e)
  letI : TopologicalSpace (Fb (what₂.places.resChar (N.w i)) (what₂.places.resChar_prime (N.w i))) := ⊥
  haveI : DiscreteTopology (Fb (what₂.places.resChar (N.w i)) (what₂.places.resChar_prime (N.w i))) := ⟨rfl⟩
  rw [e2]
  convert (isOpen_discrete {1}).preimage (continuous_redAt A i rfl h2.1) using 1
  ext g
  exact ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩
end GlobalTheory.RowPar
