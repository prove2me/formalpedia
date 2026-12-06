-- Prove2me | solution 1 for GlobalTheory.TwistFactorCompare.rat_eq_of_archM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:47.394807+00:00
-- url     : https://prove2.me/submissions/d5f25557-e13d-4aba-b22c-15b0090cc447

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
import Theorems.hex_f2.hex_5c.Thm_GlobalTheory_ThetaSpace_exists_mt_eq
import Theorems.hex_21.hex_2e.Thm_GlobalTheory_TwistFactorCompare_archM_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
theorem solution {W : HSp D} {τ : D.host.E →+* ℂ} {th : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ}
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
