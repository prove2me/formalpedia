-- Prove2me | solution 1 for GlobalTheory.AdelicScalar.integral_eq_classSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:42.813244+00:00
-- url     : https://prove2.me/submissions/21873e11-d76c-490b-a22b-61b0a23b2a28

import Mathlib
import Definitions.hex_9f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerProductFormula
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_52.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamLowNumericalEnd
import Definitions.hex_32.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainEqSum
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_8e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpNegLeNormTprodOneSubInv
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogInvOneSubLeTwoMulAbs
import Definitions.hex_37.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorLe
import Definitions.hex_98.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultRealElt
import Definitions.hex_c8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFrameMemUH
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIndexMulMass
import Definitions.hex_c4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqClassSumOfHom
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_AdelicScalar_isOpen_level
import Theorems.hex_2a.hex_d2.Thm_GlobalTheory_AdelicScalar_finLift_spec
import Theorems.hex_78.hex_15.Thm_GlobalTheory_AdelicScalar_mem_grpOf
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_AdelicScalar_integral_eq_classSum_of_hom
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_Mass_Levels_measure_comap_finE
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.AdelicScalar
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
    {ν : Measure (GA D V)} {𝓕 : Set (GA D V)} (hν : IsMeasDef V (lev D.sp.cm V.gram β L) ν 𝓕) {I : Type} [Fintype I]
    {y : I → Bridge.Gf V} (hy : Bridge.IsReps (Bridge.ratF V) (grpOf V β L) y) (Φ : GA D V → ℂ)
    (hΦ : ∀ γ ∈ GQ V, ∀ k, Lev.finE V k ∈ lev D.sp.cm V.gram β L → ∀ x, Φ (γ * x * k) = Φ x) :
    ∫ x in 𝓕, Φ x ∂ν =
      ∑ j, ((Nat.card (Bridge.stab (Bridge.ratF V) (grpOf V β L) (y j)) : ℂ))⁻¹ * Φ (finLift V (y j)) := by
  haveI := hν.1.1
  haveI : MeasurableMul (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableMulHA _ _
  haveI : BorelSpace (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA _ _
  haveI : Countable (GQ V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma _ _
  have e : (grpOf V β L).comap (finHom V).rangeRestrict = (lev D.sp.cm V.gram β L).comap (Lev.finE V) :=
    Subgroup.ext fun k => mem_grpOf V β L k
  refine integral_eq_classSum_of_hom (finHom V).rangeRestrict (GQ V) (grpOf V β L) ν ?_ ?_ hy _
    (fun j => finLift_spec V (y j)) hν.2 Φ fun γ hγ k hk x => hΦ γ hγ k ((mem_grpOf V β L k).1 hk) x
  · rw [e]; exact (isOpen_level V β L).measurableSet
  · rw [e]; exact GlobalTheory.Mass.Levels.measure_comap_finE hν.1
end GlobalTheory.AdelicScalar
