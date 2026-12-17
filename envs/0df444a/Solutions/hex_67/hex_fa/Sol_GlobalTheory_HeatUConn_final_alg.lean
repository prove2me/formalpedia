-- Prove2me | solution 1 for GlobalTheory.HeatUConn.final_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:36.235211+00:00
-- url     : https://prove2.me/submissions/eacfe62c-ce69-4367-b371-75896a1c5970

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnK
import Definitions.hex_0c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionClosedFibreEqDerivationIdentificationStatement
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorConnectionClosedFibreStatement
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_19.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorSymbolZeroEqConnection
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_FramePull_gs_one
import Theorems.hex_7c.hex_71.Thm_GlobalTheory_KS_DlogPol_gs_constFn
import Theorems.hex_94.hex_3e.Thm_GlobalTheory_KS_DlogPol_gs_one
import Theorems.hex_9e.hex_b7.Thm_GlobalTheory_KS_DlogPol_gs_pbT
import Theorems.hex_73.hex_74.Thm_GlobalTheory_KS_DlogPol_gs_rsT
import Theorems.hex_17.hex_2d.Thm_GlobalTheory_KS_DlogPol_gs_sub
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_LinDescent_gs_sub
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_PushInv_gs_sub
import Theorems.hex_c9.hex_ff.Thm_GlobalTheory_RankBundle_gs_one
import Theorems.hex_32.hex_ca.Thm_GlobalTheory_RigidLinearisation_gs_one
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_SectionKernel_gs_sub
import Theorems.hex_fa.hex_9a.Thm_GlobalTheory_ZM_RepMap_gs_one
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HeatUConn
open GlobalTheory.KS.DlogPol (gs_rsT gs_pbT gs_one gs_sub gs_constFn)
namespace GlobalTheory.HeatUConn
theorem _root_.solution {S : Type} [CommRing S] (T1 T1i T2 s d K Sg C H E e' : S) (hU : T1 * T1i = 1)
    (hH : H * (2 * e') = 1) (hEE : E * E = 0) :
    T1 * (s + E * d) * (T2 * T1i * (K * (1 + E * Sg))) =
      K * (1 + -C * E) * (T2 * s + H * E * (T2 * (2 * e' * (d + s * (Sg + C))))) := by
  linear_combination (T2 * K * (s + E * d) * (1 + E * Sg)) * hU + (-(T2 * K * E * (Sg * s + d + C * s))) * hH +
    (T2 * K * (d * Sg + 2 * e' * H * C * (d + s * Sg + s * C))) * hEE
end GlobalTheory.HeatUConn
