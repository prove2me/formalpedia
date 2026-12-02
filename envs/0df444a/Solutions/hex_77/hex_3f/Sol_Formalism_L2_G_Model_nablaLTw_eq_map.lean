-- Prove2me | solution 1 for Formalism.L2.G.Model.nablaLTw_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:00.261178+00:00
-- url     : https://prove2.me/submissions/40ec019a-17ff-4c80-b1fb-411646e10632

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_1b.hex_ec.Thm_Formalism_L2_G_Model_psiL_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_b6.Thm_Formalism_GradedWeylDivisibility_ldlat_rowAct_inv_left
import Theorems.hex_1c.hex_06.Thm_Formalism_GradedWeylDivisibility_ldlat_rowAct_inv_right
import Theorems.hex_ed.hex_68.Thm_Formalism_GradedWeylDivisibility_nablaLTwMem
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
namespace Formalism.L2.G.Model
theorem _root_.solution (R K : Type) [CommRing R] [Field K] [Algebra R K] (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det) :
    nablaLTw R K m lam g =
      (dualWeyl R (m + 1) (m + 1) (fun t => (lam t - lam (Fin.last m)).toNat)).map (psiL R K m lam g) := by
  ext F
  rw [nablaLTwMem R K m lam g hg, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, hfe⟩
    refine ⟨f, hf, ?_⟩
    have h2 : (mapAlgHom (Algebra.ofId R K)).toLinearMap f = MvPolynomial.map (algebraMap R K) f := rfl
    rw [psiL_apply, ← h2, hfe, map_smul, ldlat_rowAct_inv_right rowActMul _ hg, smul_smul,
      ← zpow_add₀ hg.ne_zero, neg_add_cancel, zpow_zero, one_smul]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, hf, ?_⟩
    have h2 : (mapAlgHom (Algebra.ofId R K)).toLinearMap f = MvPolynomial.map (algebraMap R K) f := rfl
    rw [psiL_apply, map_smul, ldlat_rowAct_inv_left rowActMul _ hg, smul_smul,
      ← zpow_add₀ hg.ne_zero, add_neg_cancel, zpow_zero, one_smul, h2]
end Formalism.L2.G.Model
