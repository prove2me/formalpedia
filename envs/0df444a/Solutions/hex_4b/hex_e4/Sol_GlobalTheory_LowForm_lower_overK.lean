-- Prove2me | solution 1 for GlobalTheory.LowForm.lower_overK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:01.911884+00:00
-- url     : https://prove2.me/submissions/d14e1a9d-780d-4068-8663-194ca8f7e111

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceLatticeLeThetaLatticeAtPlace
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLift
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTieCoordBase
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_PhaseBreaksTargetParts
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerConjFormsEqCsumAt
import Definitions.hex_0b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfTie
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerLeSpanImageKerOfSemilinear
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTransposeMajorant
import Definitions.hex_67.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapConjTransposeTwist
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowFormOfEmb
import Theorems.hex_4b.hex_9b.Thm_GlobalTheory_LowForm_exists_descent
import Theorems.hex_a2.hex_2a.Thm_GlobalTheory_LowForm_mem_orth_ker
import Theorems.hex_53.hex_23.Thm_GlobalTheory_LowForm_re_inner_self
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_a2.hex_78.Thm_GlobalTheory_ConjLiftCounterexample_gram_of_conjAt
import Theorems.hex_ad.hex_3e.Thm_GlobalTheory_ConjSpan_span_conjForms
import Theorems.hex_8c.hex_62.Thm_GlobalTheory_DegKer_exists_descent
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_4d.Thm_GlobalTheory_GaloisDescent_exists_complex_ringEquiv_comp_eq
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_LiftLower_inner_conjForms_eq_csumAt
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_LinDescent_exists_descent
import Theorems.hex_11.hex_5c.Thm_GlobalTheory_LowForm_conjLift_lower
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
open GlobalTheory.LiftLower GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowForm
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.LowForm
theorem _root_.solution (hA : GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.AdelicLiftScalar R F) (h : R.Char F) (hU : R.LUnif) (i : Fin D.R.m) {b : ℝ}
    (hb : GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.Sizes D i b) (ht : GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.PrimeToHost R A.μ0) {σ : D.what₂.LL →+* ℂ} (hσ : OverK σ)
    {v : (R.MW i σ).Vec} (hv : IsExtVec (R.MW i σ) v) {gramR c0R c0L}
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L)
    (hu : ∀ x, ∃! y, IsRatLift R i 1 x y) (hC : ConjAt R i σ 1 (c0L i)) {x : A.fam.amb.FL i A.μ0}
    {y : Fin (R.nW i) → D.what₂.LL} (hy : IsRatLift R i 1 x y)
    (hx : ∀ u, R.thG i A.μ0 (R.jV i A.μ0 u) = 0 → csumAt (A.MtCSD i A.μ0) σ x u = 0) :
    Real.exp (lowB D i b) * (csumAt (A.MtCSD i A.μ0) σ x x).re ≤ ‖(R.FW i).j σ y‖ ^ 2 := by
  have : Countable D.what₂.LL := Countable.of_equiv _ (Module.finBasis ℚ D.what₂.LL).equivFun.toEquiv.symm
  have : FiniteDimensional D.what₂.LL (A.fam.amb.FL i A.μ0) := Module.Finite.of_basis (A.MtCSD i A.μ0).basis
  refine (GlobalTheory.GaloisDescent.exists_complex_ringEquiv_comp_eq D.what₂.embLL σ).elim fun s hs => ?_
  have hs' : GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.IsEmbOverK D σ s := ⟨fun a => (hs a).symm, hσ⟩
  refine hC.2.1.elim fun μ' a => a.elim fun η' a => a.elim fun c a => a.elim fun c₁ a => a.elim fun H a =>
    a.elim fun j a => a.elim fun th hd => ?_
  refine hC.2.2.elim fun u a => a.elim fun U a => a.elim fun z a => a.elim fun ζ a => ?_
  refine (a.2.2.2 μ' η' c c₁ H j th hd).2.elim fun κ hκ => ?_
  refine (exists_descent (sgAt_mk _ R.hv0) ((R.FW i).j (sg0 D A)) (R.jV i A.μ0) (R.thG i A.μ0) 1 hu).elim fun θ hθ => ?_
  have m1 := inner_conjForms_eq_csumAt R h.models.jV gramR c0R c0L hT i σ c c₁ H j hd.2.2.1
  have m2 := GlobalTheory.ConjSpan.span_conjForms R h.models.jV gramR c0R c0L hT i σ c c₁ H j hd.2.2.1
  have m3 : ∀ u, θ u = 0 → ⟪j x, j u⟫_ℂ = 0 := fun u h0 =>
    (m1 x u).trans (hx u ((one_smul ℂ _).symm.trans ((hθ u).symm.trans
      ((congrArg ((R.FW i).j (sg0 D A)) h0).trans (LinearMap.map_zero _)))))
  have m4 := mem_orth_ker θ j ((R.FW i).j σ) th U (R.gW i σ z) κ m2 (hU i σ).1 (fun x => hκ.2 x _ (hθ x)) m3
  have m5 := conjLift_lower hA h i hb ht hs' hv hC.1 hd _ m4
  have m6 := congrArg Complex.re (GlobalTheory.ConjLiftCounterexample.gram_of_conjAt hC hd hy hy)
  have m7 := (re_inner_self _).symm.trans (m6.trans (re_inner_self _))
  have m8 := (re_inner_self _).symm.trans (congrArg Complex.re (m1 x x))
  exact (congrArg (Real.exp (lowB D i b) * ·) m8).ge.trans (m5.trans m7.ge)
end GlobalTheory.LowForm
