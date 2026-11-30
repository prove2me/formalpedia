-- Prove2me | solution 1 for GlobalTheory.Pass.ambient_h1f_of_local_finiteness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:18.218226+00:00
-- url     : https://prove2.me/submissions/b8ec177b-a25d-43fc-a0cf-94aa35d61245

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Definitions.hex_17.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataCrystallineAdmissibleStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalH1fFiniteDimensionalStatement
import Definitions.hex_7f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualContinuousIntegralOverEnlargedCoeffStatement
import Definitions.hex_3c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AmbientH1fOfLocalFiniteness
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_Pass_goodO_ringOfIntegers
import Theorems.hex_ae.hex_ab.Thm_GlobalTheory_T_local_h1f_finite_dimensional
import Theorems.hex_d6.hex_58.Thm_GlobalTheory_T_period_data_crystalline_admissible
import Theorems.hex_6a.hex_ca.Thm_GlobalTheory_T_twistedDual_continuous_integral_over_enlarged_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Pass
namespace GlobalTheory.Pass
theorem _root_.solution : Formalism.GaloisCohomology.LocalFinitenessK → ∀ (D : D7) (i : D.nd.Loc)
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i),
    Continuous (fun g => ((ρ π g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i))) →
    EmbeddingTypes.H1fFiniteRankTorsion (D := D) i ρ π dc := by
  intro hLF D i ρ π dc hc _ w hw _ C L2 _ n
  obtain ⟨⟨_, hdvr, hfr⟩, -⟩ := GlobalTheory.Pass.goodO_ringOfIntegers (D.nd.l i) C.LL
  haveI := hdvr
  haveI := hfr
  have hcont := GlobalTheory.T.twistedDual_continuous_integral_over_enlarged_coeff D i w hw C.LL C.le ρ π hc
  have hfin := GlobalTheory.T.local_h1f_finite_dimensional hLF (D.nd.l i) (D.loc (D.nd.l i)) (D.nbr i w hw).Kw C.LL D.R.r
    (TruncatedSeriesCountingIdentities.locC C (T2O D.nd i ρ π)) hcont.1 hcont.2
  exact GlobalTheory.T.period_data_crystalline_admissible (Br.PD D.loc D.nbr i w hw) (O := ↥(OL C.LL)) L2 hfin n
end GlobalTheory.Pass
