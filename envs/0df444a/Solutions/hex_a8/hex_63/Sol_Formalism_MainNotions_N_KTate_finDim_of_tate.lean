-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.finDim_of_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:51:47.005178+00:00
-- url     : https://prove2.me/submissions/3d09d689-c051-4779-a49a-dbd9ec993627

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_cb.hex_9b.Thm_Formalism_MainNotions_N_KTate_finite_H1V
import Theorems.hex_61.hex_21.Thm_Formalism_MainNotions_N_KTate_finDim_H1fV
import Theorems.hex_1a.hex_93.Thm_Formalism_MainNotions_N_KTate_latSt_open
import Theorems.hex_cd.hex_22.Thm_Formalism_MainNotions_N_KTate_latSt_div
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL OL : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing OL] [IsDomain OL] [Algebra OL LL] [TopologicalSpace LL] (A : GRep G Qp LL OL)
  {n : Type} [Fintype n] (b : Basis n LL A.V)
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution [CompactSpace G] [IsNoetherianRing OL] [IsPrincipalIdealRing OL] [IsTopologicalRing LL]
    (hO : IsOpen (Set.range (algebraMap OL LL))) [IsFractionRing OL LL]
    (hT : ∀ LA : Lattice (O := OL) A.ρ, Module.Finite OL (LatticeCohomology LA))
    {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) : FiniteDimensional LL (FiniteCohomology PD A.ρ) := by
  let b₀ := Module.finBasis LL A.V
  haveI := hT (latSt A b₀ hO)
  haveI := finite_H1V A (latSt A b₀ hO) (latSt_open A b₀ hO) (latSt_div A b₀ hO) (IsFractionRing.injective OL LL)
  exact finDim_H1fV A PD
end Formalism.MainNotions.N.KTate
