-- Prove2me | solution 1 for GlobalTheory.TorRef.PhiDivO.resInt_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:28.940744+00:00
-- url     : https://prove2.me/submissions/16074777-def9-48db-87f2-fd2eb021654a

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnConesStatement
import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasisStatement
import Definitions.hex_d3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombinationStatement
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorOrderHolds
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b8.hex_17.Thm_GlobalTheory_LocM_InvFun_eval_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.PhiDivO
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TorRef.PhiDivO
theorem _root_.solution (φs : InvFun ℤ) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X]
    [Module.Finite ℤ X] (B : X → X → ℝ) : (resInt (𝓞 E) φs).eval X B = φs.eval X B := by
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' (𝓞 E) X
  rw [InvFun.eval_eq _ hr]
  exact φs.eval_comp (r := r.restrictScalars ℤ) hr B
end GlobalTheory.TorRef.PhiDivO
