-- Prove2me | solution 1 for Formalism.L2.G.Model.bc_nablaLTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:58.399631+00:00
-- url     : https://prove2.me/submissions/50a4e2bd-b78a-41b5-ae13-d6c1f27a2aae

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_a2.hex_59.Thm_Formalism_L2_G_Model_map_smulK
import Theorems.hex_4f.hex_1e.Thm_Formalism_L2_G_Model_bc_dualWeyl
import Theorems.hex_ed.hex_18.Thm_Formalism_L2_G_Model_map_map_alg
import Theorems.hex_27.hex_ce.Thm_Formalism_L2_G_Model_det_map
import Theorems.hex_b6.hex_92.Thm_Formalism_L2_G_Model_inv_map
import Theorems.hex_1b.hex_ec.Thm_Formalism_L2_G_Model_psiL_apply
import Theorems.hex_77.hex_3f.Thm_Formalism_L2_G_Model_nablaLTw_eq_map
import Theorems.hex_9f.hex_d3.Thm_Formalism_L2_G_Model_bc_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_8f.Thm_Formalism_GradedWeylDivisibility_ldtwist_map_rowAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [IsDomain R'] [Field K']
  [Algebra R' K'] (φ : R →+* R') (φK : K →+* K')
  (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
include hφ
namespace Formalism.L2.G.Model
theorem _root_.solution (m : ℕ) (lam : Fin (m + 1) → ℤ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hg : IsUnit g.det) :
    BC (MvPolynomial.map φK) (nablaLTw R K m lam g) (nablaLTw R' K' m lam (g.map φK)) := by
  have hg' : IsUnit (g.map φK).det := by rw [det_map]; exact hg.map φK
  rw [nablaLTw_eq_map R K m lam g hg, nablaLTw_eq_map R' K' m lam _ hg']
  refine bc_map (bc_dualWeyl φ (m + 1) (m + 1) _) _ _ fun f => ?_
  rw [psiL_apply, psiL_apply, map_map_alg φ φK hφ, map_smulK, ldtwist_map_rowAct, map_zpow₀, det_map,
    inv_map φK g hg]
end Formalism.L2.G.Model
