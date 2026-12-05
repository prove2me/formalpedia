-- Prove2me | solution 1 for GlobalTheory.T.crystalline_local_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:41.374966+00:00
-- url     : https://prove2.me/submissions/c47e8275-92ba-42ef-9df8-ab710606db3b

import Mathlib
import Definitions.hex_bc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficients
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_f5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficientsStatement
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_DualTwistCrys_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.FontaineBcris → ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → SumRepresentations.At.G2 D.nd D.naut i r → D.nd.l i ≠ D.host.g 0 → D.nd.l i ≠ D.host.g 1 → GlobalTheory.PtCore.ChiOneE D i → ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (x : D.nd.X i), IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rDuO D.nd i r x))) := by
  first | exact @GlobalTheory.DualTwistCrys.main | exact GlobalTheory.DualTwistCrys.main | (intros; apply GlobalTheory.DualTwistCrys.main <;> assumption)
