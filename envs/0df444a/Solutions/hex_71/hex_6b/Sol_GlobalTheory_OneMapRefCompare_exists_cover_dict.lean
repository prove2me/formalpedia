-- Prove2me | solution 1 for GlobalTheory.OneMapRefCompare.exists_cover_dict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:01:01.769034+00:00
-- url     : https://prove2.me/submissions/108ec2a2-1ccf-46f9-b388-a148863a4c8f

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_57.hex_3a.Thm_GlobalTheory_LevelEquivCompare_inR
import Theorems.hex_f2.hex_27.Thm_GlobalTheory_Member_PrincLevel_exists_levelK_and_nhds
import Theorems.hex_28.hex_df.Thm_GlobalTheory_Member_exists_ctx
import Theorems.hex_bb.hex_29.Thm_GlobalTheory_Member_exists_iotaOK
import Theorems.hex_04.hex_79.Thm_GlobalTheory_Member_exists_pkgLaws
import Theorems.hex_8d.hex_7a.Thm_GlobalTheory_OneMapRefCompare_evR_one
import Theorems.hex_92.hex_b0.Thm_GlobalTheory_TupleCover_iotaOK_and_frame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Collected
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end Collected
end Formalism.IndefR.FWT
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (T : CoreJ D) (i : Fin D.R.m) {c' : Coeff T.Q.l} (hle : T.Q.c.F ≤ c'.F)
  (hV : T.V ((i : ℕ) + 1) (sigB T hle) = Wc D i)
include hV
set_option maxHeartbeats 1000000
theorem solution (hT : LawsJ T) {n : ℕ} (d : DeltaDat (T.Q.Xo ((i : ℕ) + 1)) c' n) (hA : d.l₂.A = 1) (h1 : d.cδ = 1) :
    ∃ (U₂ : Unf d.Xo₂ d.c₂ ((inC c').comp (d.eF.symm : d.c₂.F →+* c'.F)) D.R.r)
      (dict₂ : GA D (Wc D i) → Σ k, Frame (U₂.X k).Ψ D.R.r),
      CXiVal (Wc D i) (rank_Wc i) (inC c') (fun _ : Unit => d) (fun _ => U₂) (fun _ => dict₂) (iotaW T i)
        (T.x₀ ((i : ℕ) + 1) (sigB T hle)) (fun _ => 1) ∧ ∀ k, ModelW (Wc D i) (rank_Wc i) (U₂.X k) := by
  have hj := GlobalTheory.LevelEquivCompare.inR i
  have hpos : 1 ≤ (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q := by
    have := (GlobalTheory.Member.exists_iotaOK D T.Q hT.pins _ hj).2
    omega
  obtain ⟨hio, hx₀⟩ := GlobalTheory.TupleCover.iotaOK_and_frame T hT _ hj (sigB T hle) rfl (Wc D i) hV (rank_Wc i)
  have hg₂ : GoodEmb d.c₂ ((inC c').comp (d.eF.symm : d.c₂.F →+* c'.F)) := rfl
  obtain ⟨C, hC, hCι, hCx⟩ := (GlobalTheory.Member.exists_ctx D _ _ d.l₂ d.Xo₂ d.c₂ _ _ _ (rank_Wc i) _ hio hpos hA hg₂).2.2 _ hx₀
  obtain ⟨Kf, hKf⟩ := (GlobalTheory.Member.PrincLevel.exists_levelK_and_nhds D (Wc D i) d.l₂.M).1
  obtain ⟨un, dict, mu, -, -, hP⟩ := GlobalTheory.Member.exists_pkgLaws D _ _ _ _ _ _ _ _ C hC Kf hKf 1
    ⟨continuous_const, fun _ => rfl⟩ (fun _ => rfl)
  obtain ⟨g, e, F, ik, φ, th, hth, hdu, hdl⟩ := hP.dictLaws
  refine ⟨C.unf un, dict, ⟨1, ⟨1, one_pos, one_pow 1⟩, fun _ => ⟨hP.unf, hP.modelW, g, e, F, ik, φ, th, hth, ?_,
    fun h γ _ => ?_⟩⟩, hP.modelW⟩
  · rw [hCι, hCx] at hdl
    exact hdl
  · haveI : IsReduced (CAt ((inC c').comp (d.eF.symm : d.c₂.F →+* c'.F))) := inferInstanceAs (IsReduced ℂ)
    refine (dif_pos (hdu.2.2.2.1 h)).trans ?_
    rw [h1, evR_one]
    exact (one_mul (1 : ℂ)).symm
