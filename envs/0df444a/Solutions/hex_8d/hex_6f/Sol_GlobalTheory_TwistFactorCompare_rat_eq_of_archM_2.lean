-- Prove2me | solution 2 for GlobalTheory.TwistFactorCompare.rat_eq_of_archM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:54.796708+00:00
-- url     : https://prove2.me/submissions/7a38132d-92d8-4321-af71-2b7c8f5f8f0e

import Mathlib
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrameConstantTwistFactor
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTwistColumns
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_f4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLaws
import Definitions.hex_56.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilRepRationalPointsThetaFunctionsFock
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannForm
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicThetaConstants
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Theorems.hex_21.hex_2e.Thm_GlobalTheory_TwistFactorCompare_archM_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f2.hex_5c.Thm_GlobalTheory_ThetaSpace_exists_mt_eq
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.TwistFactorCompare
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.TwistFactorCompare
theorem _root_.solution {W : HSp D} {τ : D.host.E →+* ℂ} {th : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ}
    (hth : Formalism.MainNotions.StandardLattice.IsInfEmb τ th) {γ γ' h : GA D W} (hγ : γ ∈ GQ W) (hγ' : γ' ∈ GQ W)
    (e : archM W th (γ * h) = archM W th (γ' * h)) : γ = γ' := by
  have e1 : archM W th γ = archM W th γ' := by
    rw [← mul_inv_cancel_right γ h, ← mul_inv_cancel_right γ' h, archM_mul W th (γ * h), archM_mul W th (γ' * h), e]
  obtain ⟨m, hm⟩ := ThetaSpace.exists_mt_eq W hγ
  obtain ⟨m', hm'⟩ := ThetaSpace.exists_mt_eq W hγ'
  have key : ∀ (g : GA D W) (n : Matrix (Fin W.rank) (Fin W.rank) D.host.E), mt W g = n.map (incA D) →
      ∀ a b, archM W th g a b = τ (n a b) := fun g n hn a b => by
    have : archM W th g a b = th (infPart D (mt W g a b)) := rfl
    rw [this, hn]
    exact hth.1 _
  have e2 : m = m' := Matrix.ext fun a b => τ.injective (by rw [← key γ m hm, ← key γ' m' hm', e1])
  exact Subtype.ext (Units.ext (hm.trans (e2 ▸ hm'.symm)))
end GlobalTheory.TwistFactorCompare
