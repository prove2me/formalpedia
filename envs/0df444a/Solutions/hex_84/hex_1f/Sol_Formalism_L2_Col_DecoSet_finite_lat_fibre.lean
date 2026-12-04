-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.finite_lat_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:16.819667+00:00
-- url     : https://prove2.me/submissions/c677bc45-9942-4f31-b08e-309b29f0c436

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_b3.hex_c2.Thm_Formalism_L2_Col_DecoSet_finite_fibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (N : UniLat E n) : Finite {d : DecoSet E n ST SG // d.lat = N} := by
  have h := DecoSet.finite_fibre (ST := ST) (SG := SG) N.1 N.2.1.fg
  have : Finite {d : DecoSet E n ST SG | d.1.N = N.1} := h
  refine Finite.of_injective
    (fun d : {d : DecoSet E n ST SG // d.lat = N} =>
      (⟨d.1, congrArg Subtype.val d.2⟩ : {d : DecoSet E n ST SG | d.1.N = N.1})) ?_
  intro a b hab
  exact Subtype.ext (congrArg (fun d : {d : DecoSet E n ST SG | d.1.N = N.1} => d.1) hab)
end DecoSet
end Formalism.L2.Col
