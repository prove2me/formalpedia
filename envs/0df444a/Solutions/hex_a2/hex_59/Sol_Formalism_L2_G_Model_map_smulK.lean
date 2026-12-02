-- Prove2me | solution 1 for Formalism.L2.G.Model.map_smulK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:43:58.246215+00:00
-- url     : https://prove2.me/submissions/51660455-7b28-4d46-9460-db8a75827252

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {R K R' K' : Type} [CommRing R] [CommRing K] [Algebra R K] [CommRing R'] [CommRing K'] [Algebra R' K']
  (φ : R →+* R') (φK : K →+* K') (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
namespace Formalism.L2.G.Model
theorem _root_.solution {τ : Type} (c : K) (P : MvPolynomial τ K) :
    MvPolynomial.map φK (c • P) = φK c • MvPolynomial.map φK P := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
end Formalism.L2.G.Model
