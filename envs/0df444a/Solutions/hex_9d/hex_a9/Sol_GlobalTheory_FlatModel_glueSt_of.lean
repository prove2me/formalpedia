-- Prove2me | solution 1 for GlobalTheory.FlatModel.glueSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:17.363271+00:00
-- url     : https://prove2.me/submissions/ffd9e363-c983-4b9b-9cd6-faa341f1794a

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_c8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStatementHoldsStatement
import Definitions.hex_7a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionStatementHoldsStatement
import Definitions.hex_28.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularityOfDensityStatement
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfConnectedDensityStatement
import Definitions.hex_55.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectedness
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_c0.hex_35.Thm_GlobalTheory_T_density_statement_holds
import Theorems.hex_a3.hex_64.Thm_GlobalTheory_T_modularity_of_density
import Theorems.hex_28.hex_e9.Thm_GlobalTheory_T_principal_of_connected_density
import Theorems.hex_8c.hex_c3.Thm_GlobalTheory_T_restriction_statement_holds
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
theorem _root_.solution (hC : ConnSt) (hZ : GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits.PropZ) : GlueSt := by
  intro F _ _ V p _ hp X s Xw hN hP hF hXw hG n K hK hCh
  obtain ⟨X₁, s₁, Xw₁, K₁, hI₁, hN₁, hP₁, hF₁, hXw₁, hG₁, hK₁, hCh₁, hT₁⟩ :=
    GlobalTheory.T.restriction_statement_holds F V p hp X s Xw hN hP hF hXw hG n K hK hCh
  obtain ⟨X₂, s₂, Xw₂, K₂, hI₂, hN₂, hP₂, hF₂, hXw₂, hG₂, hK₂, hCh₂, hT₂⟩ :=
    GlobalTheory.T.modularity_of_density GlobalTheory.T.density_statement_holds F V p hp X₁ s₁ Xw₁ hI₁ hN₁ hP₁ hF₁ hXw₁ hG₁ n K₁ hK₁ hCh₁
  obtain ⟨ρ, hρ⟩ := GlobalTheory.T.principal_of_connected_density hC hZ GlobalTheory.T.density_statement_holds F V p hp X₂ s₂ Xw₂ hI₂ hN₂ hP₂ hF₂ hXw₂ hG₂ K₂ hK₂ hCh₂
  refine ⟨ρ, fun yb hyb κ hκ => ?_⟩
  obtain ⟨yb₁, h1, hs1⟩ := hT₁ yb hyb
  obtain ⟨yb₂, h2, hs2⟩ := hT₂ yb₁ h1
  exact hρ yb₂ h2 κ (hs2 (hs1 hκ))
end GlobalTheory.FlatModel
