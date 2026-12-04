-- Prove2me | solution 1 for GlobalTheory.RowPar.exists_isRbar_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:32:39.899149+00:00
-- url     : https://prove2.me/submissions/6a05c652-f5c9-4634-9396-b5c9eb02462f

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
import Theorems.hex_e0.hex_51.Thm_GlobalTheory_RowPar_exists_ss
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
theorem _root_.solution {σ : what₂.FT} {w : what₂.places.Pl} {i : N.Loc} {Sig : List (Formalism.BasicNotions.Part A.CG)}
    (h1 : HasParamW N A i σ Sig) {O : Type} [CommRing O] (φ : O →+* B₀ w) (ρ : G H.E N.Om →* GL (Fin R.r) O)
    (ho : IsOpen ((mapRep ((κ w).comp φ) ρ).ker : Set (G H.E N.Om)))
    (h2 : ∀ᶠ v in cofinite, IsSplitPl H v → ∀ (B : ValuationSubring N.Om) (s : G H.E N.Om),
      IsPlaceOver (F := H.E) B v → IsFrob (F := H.E) B (normV v) s →
      (ρ s : Matrix (Fin R.r) (Fin R.r) O).charpoly.map ((B₀ w).subtype.comp φ) =
        galPol A (A.lpTw (isoLoc N A Sig v) ((1 - (R.r : ℝ)) / 2))) :
    ∃ r, IsRbar A B₀ κ σ w r ∧ ∀ g, (r g : Matrix (Fin R.r) (Fin R.r) _).charpoly =
      (ρ g : Matrix (Fin R.r) (Fin R.r) O).charpoly.map ((κ w).comp φ) := by
  obtain ⟨r, hs, hk, hc⟩ := exists_ss (mapRep ((κ w).comp φ) ρ)
  refine ⟨r, ⟨hs, Subgroup.isOpen_mono hk ho, i, Sig, h1, ?_⟩, fun s => (hc s).trans (Matrix.charpoly_map _ _)⟩
  filter_upwards [h2] with v e hv B s hB hs
  refine ⟨(ρ s : Matrix (Fin R.r) (Fin R.r) O).charpoly.map φ, ?_, ?_⟩
  · rw [Polynomial.map_map]
    exact e hv B s hB hs
  · rw [Polynomial.map_map]
    exact (hc s).trans (Matrix.charpoly_map _ _)
end GlobalTheory.RowPar
