-- Prove2me | solution 1 for GlobalTheory.AboveL.Model.restricts_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:43:53.142998+00:00
-- url     : https://prove2.me/submissions/60fec146-dc90-49e6-8f96-97862b85442f

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MonodromyZeroIffRestricts
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open GlobalTheory GlobalTheory.AboveL GlobalTheory.AboveL.Model
variable {K L Ω : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] {A : ValuationSubring Ω}
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)} {h : IsPlaceOver A v} {h' : IsPlaceOver A v'}
variable [Algebra K L] [IsScalarTower K L Ω]
namespace GlobalTheory.AboveL.Model
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V) (x' : WD h') :
    Restricts (WD.mk a) x' ↔ x' = WD.mk (repRes h' a) := by
  constructor
  · rintro ⟨n, a₁, b, h1, rfl, h3, h4⟩
    obtain ⟨e, e1, e2⟩ := WD.mk_eq_mk.1 h1
    refine WD.sound ⟨e, fun σ u => ?_, fun u => ?_⟩
    · rw [h4 (weilRes h h' σ) σ fun _ => rfl]; exact e1 _ u
    · rw [h3]; exact e2 u
  · rintro rfl
    let e := (Module.finBasis ℂ V).equivFun
    refine ⟨_, a.transport e, (repRes h' a).transport e, WD.sound (a.iso_transport e).symm,
      WD.sound ((repRes h' a).iso_transport e).symm, rfl, fun σ σ' hσ => ?_⟩
    rw [show σ = weilRes h h' σ' from Subtype.ext (AlgEquiv.ext hσ)]
    rfl
end GlobalTheory.AboveL.Model
