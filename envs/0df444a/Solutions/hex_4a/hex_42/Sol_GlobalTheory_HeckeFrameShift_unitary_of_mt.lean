-- Prove2me | solution 1 for GlobalTheory.HeckeFrameShift.unitary_of_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:28:54.03527+00:00
-- url     : https://prove2.me/submissions/2fd37324-5b19-428e-b45f-13440be6dacc

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImSpan
import Theorems.hex_e9.hex_a2.Thm_Formalism_L2_Theta_mt_rel
import Theorems.hex_70.hex_31.Thm_GlobalTheory_MixModel_incA_injective
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_MixModel_rat_conjTranspose
import Theorems.hex_d8.hex_f5.Thm_GlobalTheory_MixModel_rat_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrameShift
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped ComplexConjugate TensorProduct
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.HeckeFrameShift
theorem _root_.solution {i : Fin D.R.m} {δ : GA D (Wc D i)} {M : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) D.host.E}
    (hM : Formalism.L2.Theta.mt (Wc D i) δ = M.map (Formalism.L2.Theta.incA D)) :
    Mᴴ * (Wc D i).gram * M = (Wc D i).gram ∧ IsUnit M.det := by
  refine ⟨?_, ?_⟩
  · apply GlobalTheory.MixModel.rat_injective
    have h := mt_rel (Wc D i) δ
    rw [hM] at h
    rw [GlobalTheory.MixModel.rat_mul, GlobalTheory.MixModel.rat_mul, GlobalTheory.MixModel.rat_conjTranspose]
    exact h
  · refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have h1 := congrArg Matrix.det (Units.mul_inv (matHom (Wc D i) δ))
    rw [Matrix.det_mul, Matrix.det_one] at h1
    change (Formalism.L2.Theta.mt (Wc D i) δ).det * _ = 1 at h1
    have e : (M.map (Formalism.L2.Theta.incA D)).det = Formalism.L2.Theta.incA D M.det := ((Formalism.L2.Theta.incA D).map_det M).symm
    rw [hM, e, h0, map_zero, zero_mul] at h1
    exact zero_ne_one (GlobalTheory.MixModel.incA_injective (D := D) (by rw [map_zero, map_one]; exact h1))
end GlobalTheory.HeckeFrameShift
