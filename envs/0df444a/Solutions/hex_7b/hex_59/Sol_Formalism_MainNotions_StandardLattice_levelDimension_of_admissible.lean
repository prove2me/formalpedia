-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.levelDimension_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:25.178591+00:00
-- url     : https://prove2.me/submissions/03c52b2b-24d3-4281-86ae-1bd716069bc3

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e8.hex_7d.Thm_Formalism_UG_P_UG_inclusion_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) (h17 : adm17 D Lv) (hp : Conclusion4p D Lv) : SmallOrderPrimeLogSumBound D Lv := by
  let _ := D.host.cmStar
  intro hg u c
  have h := h17 hg u (hp u) c
  have hnt : Nontrivial (IsDedekindDomain.FiniteAdeleRing (𝓞 D.host.F) D.host.F) :=
    (RestrictedProduct.evalRingHom (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.F) => w.adicCompletion D.host.F) (Lv u).w1).domain_nontrivial
  have key : ∀ γ : (D.mem u).C.stab 0 c, (Lv u).stabI c γ = 1 := by
    intro γ
    have h1 := ((Lv u).stabI_range c ((Lv u).stabI c γ).1 ((Lv u).stabI c γ).2).1 ⟨γ, rfl⟩
    have h2 : Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (IsDedekindDomain.FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        ((Lv u).stabI c γ).1 ∈
        Formalism.UG.ratPts D.sp.cm.sig D.sp.gram0 (IsDedekindDomain.FiniteAdeleRing (𝓞 D.host.F) D.host.F) :=
      Subgroup.mem_map.2 ⟨_, ((Lv u).stabI c γ).2, rfl⟩
    have h3 := (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_inf.2 ⟨h2, h1⟩))
    apply Subtype.ext
    exact Formalism.UG.P.UG_inclusion_injective _ _ _ _ hnt (h3.trans (map_one _).symm)
  exact ⟨fun a b => (Lv u).stabI_inj c ((key a).trans (key b).symm)⟩
end Formalism.MainNotions.StandardLattice
