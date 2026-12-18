-- Prove2me | solution 1 for GlobalTheory.ChainDesc.map_rho_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:14:41.981485+00:00
-- url     : https://prove2.me/submissions/68ab07e2-7a65-49cd-882b-b6a79bb56767

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFamilyFiniteLocallyFreeStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfPStatement
import Definitions.hex_17.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherentStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueLieDifferentialsStatement
import Definitions.hex_33.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverAdditiveStatement
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverFreeModuleStatement
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExactStatement
import Definitions.hex_e0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverQuotientStatement
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuotientModuleStatement
import Definitions.hex_83.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPUniqueStatement
import Definitions.hex_77.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueBelowLengthStatement
import Definitions.hex_be.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibreStatement
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointFactorsAffineCoverStatement
import Definitions.hex_6b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUniqueStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverCompatStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFiniteRelationsAffineOpenStatement
import Definitions.hex_72.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanBoundedDenominatorsStatement
import Definitions.hex_55.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverCompatStatement
import Definitions.hex_45.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditiveStatement
import Definitions.hex_6b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverUniqueStatement
import Definitions.hex_25.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundle
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] {p h o : ℕ} {π : A} {γ : ℕ → A} {Lie Om : Type}
    [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] {π' : A'} {γ' : ℕ → A'} {Lie' Om' : Type}
    [AddCommGroup Lie'] [Module A' Lie'] [AddCommGroup Om'] [Module A' Om'] {C : RChain p A h o π γ Lie Om}
    {C' : RChain p A' h o π' γ' Lie' Om'} {φ : A →+* A'} {M : Matrix (Fin h) (Fin h) ℤ} {l : Lie → Lie'} {m : Om → Om'}
    (k : C.Map C' φ M l m) {w : Om} {w' : Om'} (e : m w = w') {y : C.L 0}
    (hy : C.ρ w = Submodule.Quotient.mk (Submodule.Quotient.mk y)) :
    ∃ y' : C'.L 0, y'.1 = mv φ M y.1 ∧ C'.ρ w' = Submodule.Quotient.mk (Submodule.Quotient.mk y') :=
  ⟨⟨_, k.mem 0 _ y.2⟩, rfl, e ▸ k.ρ w y _ rfl hy⟩
end GlobalTheory.ChainDesc
