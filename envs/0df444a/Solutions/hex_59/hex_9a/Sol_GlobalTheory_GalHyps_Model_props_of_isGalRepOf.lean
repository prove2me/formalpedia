-- Prove2me | solution 1 for GlobalTheory.GalHyps.Model.props_of_isGalRepOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:38.716908+00:00
-- url     : https://prove2.me/submissions/cf598a1b-3d34-4f72-bc35-eebcea038904

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
import Definitions.hex_40.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsPolarizedOne_b0da6ee50de5d1d5
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Theorems.hex_33.hex_92.Thm_GlobalTheory_GalHyps_Model_isLAdicCharOf_unique
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_76.hex_8a.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_tempered_wdOf
import Theorems.hex_3f.hex_8b.Thm_GlobalTheory_GalOfCusp_IsGalRepOf_wdOf_eq
import Theorems.hex_57.hex_f9.Thm_GlobalTheory_LocLanglands_IsRec_toLit
import Theorems.hex_47.hex_e9.Thm_GlobalTheory_LocLanglands_Laws_toLit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalHyps GlobalTheory.GalHyps.Model
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
variable {π : CuspSub E a} {χ : HChar (maximalRealSubfield E)} {ι : Qbar l ≃+* ℂ}
  {r : G E Ω →* GL (Fin a) (Qbar l)} {wt : ℤ} {HT : (E →+* Qbar l) → Multiset ℤ}
namespace GlobalTheory.GalHyps.Model
theorem _root_.solution
    (hrec : ∀ (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w), ∃ rc, IsRec h rc)
    (H : IsGalRepOf π χ ι r wt HT) : Props π χ ι r wt HT := by
  have key : ∀ {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} {rc},
      IsTheRec h rc → IsRec h rc := fun {A w h rc} hrc => by
    obtain ⟨rc', h'⟩ := hrec A w h
    exact hrc.2 rc' h'.toLit ▸ h'
  exact
  { cont := H.cont
    ss := H.ss
    pol := fun μ hμ c hc => by
      obtain ⟨μ', h1, h2⟩ := H.pol
      rw [isLAdicCharOf_unique hμ h1]
      exact h2 c hc
    away := fun w hl A h rc hrc σ hσ => (H.away w hl A h rc (key hrc) σ hσ).wdOf_eq hl
    pure := fun w hl A h => H.tempered_wdOf hl h
    weights := fun τ m hm => by
      rw [H.weights τ, CG.HasInfChar.infChar_eq (π := CG.mk π) hm]
    weights_conj := H.weights_conj
    above := fun P AI T w A h O _ _ _ Bw hj =>
      have K := H.above P AI T w A h O Bw hj
      ⟨K.deRham, K.jumps, fun σ hσ hI => ⟨(K.iwahori σ hσ hI).1, fun rc hrc => (K.iwahori σ hσ hI).2 rc (key hrc)⟩,
        K.crys⟩ }
end GlobalTheory.GalHyps.Model
