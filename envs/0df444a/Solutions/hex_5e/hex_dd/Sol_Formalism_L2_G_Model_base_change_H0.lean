-- Prove2me | solution 1 for Formalism.L2.G.Model.base_change_H0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:45.724843+00:00
-- url     : https://prove2.me/submissions/f546a2b1-0c3f-463e-a50e-7af4279d90a7

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_27.hex_ce.Thm_Formalism_L2_G_Model_det_map
import Theorems.hex_4c.hex_35.Thm_Formalism_L2_G_Model_bc_nablaLTw
import Theorems.hex_2c.hex_0e.Thm_Formalism_L2_G_Model_bc_colSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep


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
theorem _root_.solution (hinj : Function.Injective (algebraMap R K)) (hinj' : Function.Injective (algebraMap R' K'))
    (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (Λ : Submodule R (Fin (m + 1) → K)) (Λ' : Submodule R' (Fin (m + 1) → K')) (hΛ : IsLattice R Λ)
    (hb : BC (vecS φ φK hφ (m + 1)) Λ Λ') :
    BC (MvPolynomial.map φK) (H0 R m lam Λ) (H0 R' m lam Λ') := by
  obtain ⟨g, hg, rfl⟩ := hΛ
  have h1 : Λ' = colSpan R' (g.map φK) := hb.trans (bc_colSpan φ φK hφ g).symm
  have hg' : IsUnit (g.map φK).det := by rw [det_map]; exact hg.map φK
  rw [h1, H0_eq_twisted_nabla (la_indep hinj) m lam hlam g hg, H0_eq_twisted_nabla (la_indep hinj') m lam hlam _ hg']
  exact bc_nablaLTw φ φK hφ m lam g hg
end Formalism.L2.G.Model
