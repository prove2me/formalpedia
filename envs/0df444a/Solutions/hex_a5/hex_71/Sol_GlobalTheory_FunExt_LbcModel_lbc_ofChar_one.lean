-- Prove2me | solution 1 for GlobalTheory.FunExt.LbcModel.lbc_ofChar_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:30.149288+00:00
-- url     : https://prove2.me/submissions/c839cb3c-d2b6-4379-9e21-e0d30c97dda1

import Mathlib
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
import Definitions.hex_3f.hex_78.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ScholzeFunctorialExtension_56a0addf0875c7a1
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1c.hex_56.Thm_GlobalTheory_LBC_isLBC_one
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
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.LbcModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
namespace GlobalTheory.FunExt.LbcModel
theorem _root_.solution (f : v.adicCompletion K →+* u.adicCompletion L) (hf : Continuous f)
    (hK : ∀ z : K, f (algebraMap K _ z) = algebraMap L _ (algebraMap K L z))
    (hd : letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
      0 < Module.finrank (v.adicCompletion K) (u.adicCompletion L)) :
    lbc K L v u (IrrGL.ofChar (1 : (v.adicCompletion K)ˣ →* ℂˣ) isSmoothChar_one)
      (IrrGL.ofChar (1 : (u.adicCompletion L)ˣ →* ℂˣ) isSmoothChar_one) :=
  by
  refine ⟨f, hf, hK, ?_⟩
  letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
  exact fun s _ => ⟨1, _, _, rfl, rfl, LBC.isLBC_one s hd⟩
end GlobalTheory.FunExt.LbcModel
