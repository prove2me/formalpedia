-- Prove2me | solution 1 for GlobalTheory.HtGen.residueCharacteristic_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:08:37.16847+00:00
-- url     : https://prove2.me/submissions/35db5aa1-2289-4782-ab0b-2991131f540f

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescaling
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCover
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurves
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefIndicatorsStatement
import Definitions.hex_22.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPowerStatement
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGeneratedStatement
import Definitions.hex_3d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSplitNormalBaseStatement
import Definitions.hex_1c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharTangentFamilyStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefPartialSums
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_47.hex_9f.Thm_GlobalTheory_GoodCharsCompare_Tr_dvd
import Theorems.hex_cd.hex_7c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_IsCoverHalf_dvd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6d.hex_f2.Thm_GlobalTheory_ShFam_Pad_ioOf_spec
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen
open GlobalTheory.LineNorm GlobalTheory.Cartier
namespace GlobalTheory.HtGen
theorem _root_.solution {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (e : TrueGeo.Ext v) {l : ℕ}
    (hl : l.Prime) (h : (l : 𝓞 F) ∈ v.asIdeal) : resP v = l := by
  obtain ⟨hp, -⟩ := ioOf_spec F v e
  refine (Nat.prime_dvd_prime_iff_eq hp hl).1 (ringChar.dvd ?_)
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 h
end GlobalTheory.HtGen
