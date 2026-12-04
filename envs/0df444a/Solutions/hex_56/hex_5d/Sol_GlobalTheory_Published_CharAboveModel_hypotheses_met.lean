-- Prove2me | solution 1 for GlobalTheory.Published.CharAboveModel.hypotheses_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:20.074546+00:00
-- url     : https://prove2.me/submissions/7bcc215b-8433-4439-bbe5-f65941d47f2a

import Mathlib
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMemJumpTypeTwo
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Theorems.hex_09.hex_fc.Thm_GlobalTheory_Published_CharAboveModel_absPow_isAlgPos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_a9.Thm_GlobalTheory_HeckeGal_IsGlobalArtin_exists_isLAdicOf
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_89.hex_e5.Thm_GlobalTheory_PlaceBridge_exists_locBridge
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharAboveModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Published.CharAboveModel
theorem _root_.solution [IsAlgClosure E Ω] (ι : Qbar l ≃+* ℂ) (art : Ideles E →* Gab E Ω) (ha : IsGlobalArtin art)
    (m : ℕ) (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ placesOver E l) :
    ∃ μ : G E Ω →* (Qbar l)ˣ, IsAlgPos (absPow E m) (fun _ => (m : ℤ)) ∧ Continuous μ ∧
      IsLAdicOf art ι (absPow E m) (fun _ => (m : ℤ)) μ ∧ ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧
      ∃ (LL : FinExt l) (Bw : LocBridge l E Ω (Dec (F := E) A) ↥(OL LL)), GlobalTheory.Pst.Induces Bw ∧
        ∃ (τ : E →+* Qbar l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥Bw.Kw.1), IsInduced Bw τ τ' := by
  obtain ⟨μ, h1, h2⟩ := ha.exists_isLAdicOf ι (absPow_isAlgPos E m)
  obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w
  obtain ⟨j, L0, hj, H⟩ := GlobalTheory.PlaceBridge.exists_locBridge l E Ω w A hw hA
  obtain ⟨Bw, e, -⟩ := H L0 le_rfl
  exact ⟨μ, absPow_isAlgPos E m, h1, h2, A, hA, L0, Bw, fun x => by rw [e]; exact hj x,
    Bw.j.comp (algebraMap E Ω), AlgHom.id _ _, fun _ => rfl⟩
end GlobalTheory.Published.CharAboveModel
