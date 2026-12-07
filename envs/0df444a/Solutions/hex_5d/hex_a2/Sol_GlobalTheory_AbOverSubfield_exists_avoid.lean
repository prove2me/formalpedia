-- Prove2me | solution 1 for GlobalTheory.AbOverSubfield.exists_avoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:20.120819+00:00
-- url     : https://prove2.me/submissions/e1a5cdf1-6d37-4245-8ddb-892d368104af

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_a1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianTotallyRealExtPrescribedCompletionStatement
import Definitions.hex_bf.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianOverSubfield
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_eq_of_le
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
open GlobalTheory GlobalTheory.AbOverSubfield
namespace GlobalTheory.AbOverSubfield
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hvT : v ∉ T) :
    ∃ c : 𝓞 F, c ∉ v.asIdeal ∧ ∀ u ∈ T, c ∈ u.asIdeal := by
  classical
  have : ∀ u ∈ T, ∃ a : 𝓞 F, a ∈ u.asIdeal ∧ a ∉ v.asIdeal := by
    intro u hu
    by_contra hc
    push_neg at hc
    have hle : u.asIdeal ≤ v.asIdeal := hc
    have := u.isMaximal.eq_of_le v.isPrime.ne_top hle
    exact hvT (HeightOneSpectrum.ext this ▸ hu)
  choose! a ha using this
  refine ⟨∏ u ∈ T, a u, ?_, fun u hu => ?_⟩
  · intro hmem
    obtain ⟨u, hu, hau⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).1 hmem
    exact (ha u hu).2 hau
  · rw [← Finset.mul_prod_erase T a hu]
    exact Ideal.mul_mem_right _ _ (ha u hu).1
end GlobalTheory.AbOverSubfield
