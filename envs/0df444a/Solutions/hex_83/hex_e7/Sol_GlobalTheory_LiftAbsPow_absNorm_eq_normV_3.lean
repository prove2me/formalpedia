-- Prove2me | solution 3 for GlobalTheory.LiftAbsPow.absNorm_eq_normV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:09:57.645637+00:00
-- url     : https://prove2.me/submissions/3ce77683-76f7-475b-b598-6c2906d212d3

import Mathlib
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoTame
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqNormV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.LiftAbsPow
open GlobalTheory.CuspRep.InfType GlobalTheory.HeckeGal.Model
theorem solution {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Ideal.absNorm v.asIdeal = normV v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Ideal.absNorm; try unfold v.asIdeal; try unfold normV; first | rfl | ring | abel | norm_num | simp_all | grind)
