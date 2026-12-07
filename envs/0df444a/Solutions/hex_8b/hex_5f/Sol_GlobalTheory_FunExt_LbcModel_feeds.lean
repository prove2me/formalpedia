-- Prove2me | solution 1 for GlobalTheory.FunExt.LbcModel.feeds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:28.049365+00:00
-- url     : https://prove2.me/submissions/13a3a1e3-e93e-42bd-9474-cccc208a4da8

import Mathlib
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
import Definitions.hex_3f.hex_78.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ScholzeFunctorialExtension_56a0addf0875c7a1
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.LbcModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
namespace GlobalTheory.FunExt.LbcModel
theorem _root_.solution (hS : GlobalTheory.Published.ScholzeFunctorialExtension) : ∃ σ : SigFam,
    ∀ (K L Ω : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω] (A : ValuationSubring Ω)
      (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 L)) (h : IsPlaceOver A v) (h' : IsPlaceOver A u)
      (x : IrrGL (v.adicCompletion K)) (X : IrrGL (u.adicCompletion L)), x.IsCusp → lbc K L v u x X →
      (∀ f : v.adicCompletion K →+* u.adicCompletion L,
        letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
        (Module.finrank (v.adicCompletion K) (u.adicCompletion L)).Prime ∧
          ∃ s : u.adicCompletion L ≃ₐ[v.adicCompletion K] u.adicCompletion L, s ≠ 1) →
      GlobalTheory.LocLanglands.WDRel (RingEquiv.refl Ω) (σ K Ω A v h x) (σ L Ω A u h' X) := by
  obtain ⟨σ, -, -, H⟩ := hS
  refine ⟨σ, fun K L Ω _ _ _ _ _ _ _ _ _ _ _ A v u h h' x X hx hl hp => ?_⟩
  obtain ⟨f, hf, hK, hB⟩ := hl
  exact H K L Ω A v u h h' f hf hK (hp f).1 (hp f).2 x X hx hB
end GlobalTheory.FunExt.LbcModel
