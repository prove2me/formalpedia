-- Prove2me | solution 1 for levFinIdx_of_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:10.707571+00:00
-- url     : https://prove2.me/submissions/18d8e4a9-60c3-4b79-8c13-f35252d08c5d

import Definitions.hex_27.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelProdIdx
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_1f.hex_d8.Def_Formalism_PeriodIntegrals_LevelProdIdx
import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem _root_.solution (h : PI.LevelProdIdx) (hc : Formalism.BasicNotions.CMData F E) (S : Formalism.BasicNotions.HSpace E)
    (Lb : Submodule (𝓞 E) (Fin S.rank → E))
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin S.rank) (E ⊗[F] v.adicCompletion F)))
    (U : Subgroup (GL (Fin S.rank) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
    (hfin : Module.Finite (𝓞 E) Lb) (hspan : Submodule.span E (Lb : Set (Fin S.rank → E)) = ⊤)
    (hU : ∀ x, x ∈ U ↔ x ∈ UPts hc.sig S.gram (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v)
    (hlev : ∀ v, Uloc v ≤ levelVL hc.sig S.gram v Lb)
    (hcof : {v | Uloc v ≠ levelVL hc.sig S.gram v Lb}.Finite)
    (hidx : ∀ v, (Uloc v).relIndex (levelVL hc.sig S.gram v Lb) ≠ 0) :
    Formalism.L2.G.LevFinIdx hc S Lb U :=
  h F E S.rank hc.sig S.gram Lb Uloc U hfin hspan hU hlev hcof hidx
