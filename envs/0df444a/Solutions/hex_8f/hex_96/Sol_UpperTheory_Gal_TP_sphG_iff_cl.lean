-- Prove2me | solution 1 for UpperTheory.Gal.TP.sphG_iff_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:18:06.743511+00:00
-- url     : https://prove2.me/submissions/5dbfd60f-cedf-480d-8dc8-1242ff7e4642

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRegAlgTwistOfHalfIntegral
import Definitions.hex_6d.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_SubtractOf
import Definitions.hex_69.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CoreAtIffRowAt
import Theorems.hex_41.hex_55.Thm_UpperTheory_Gal_TP_map_wtJumps
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC
open UpperTheory.V.Af (FrobEig algSat RepIso tw)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP
open Sub
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.Gal.TP
theorem _root_.solution (hS : SatPol) {a : ℕ} (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) (w : HeightOneSpectrum (𝓞 E))
    (B : Multiset ℂˣ) (lam : (E →+* ℂ) → DomWeight a) :
    (∀ c, GlobalTheory.Row9.SphG c ι r w B fun τ => infOfWeight (lam τ)) ↔
      Cl ι r w (algSat a (normV w) B) (GlobalTheory.GalDef.jumpsOf ι lam) := by
  constructor
  · intro h
    refine ⟨h .unr, fun P AI hT A hA O _ _ _ Bw hj => ⟨h .crys P AI hT A hA O Bw hj, (h .dR P AI hT A hA O Bw hj).1,
      fun τ LL' τ' hi => (h .dR P AI hT A hA O Bw hj).2 τ LL' τ' hi _ (map_wtJumps _), fun g => ?_⟩⟩
    rw [← hS E Ω A w hA a B g]
    exact h .phi P AI hT A hA O Bw hj g
  · rintro ⟨h1, h2⟩ c
    cases c with
    | unr => exact h1
    | dR =>
      intro P AI hT A hA O _ _ _ Bw hj
      refine ⟨(h2 P AI hT A hA O Bw hj).2.1, fun τ LL' τ' hi J hJ => ?_⟩
      have e : J = wtJumps (lam (ι.toRingHom.comp τ)) :=
        Multiset.map_injective Int.cast_injective (hJ.trans (map_wtJumps _).symm)
      rw [e]
      exact (h2 P AI hT A hA O Bw hj).2.2.1 τ LL' τ' hi
    | crys => exact fun P AI hT A hA O _ _ _ Bw hj => (h2 P AI hT A hA O Bw hj).1
    | phi =>
      intro P AI hT A hA O _ _ _ Bw hj g
      rw [hS E Ω A w hA a B g]
      exact (h2 P AI hT A hA O Bw hj).2.2.2 g
end UpperTheory.Gal.TP
