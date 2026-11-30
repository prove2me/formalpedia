-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensUnivDeg.alpha_locInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:48.455059+00:00
-- url     : https://prove2.me/submissions/f3a1e310-b1be-44cb-b39f-48d2976a8e4b

import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
import Definitions.hex_4a.hex_fd.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingDegreewiseUniversalOfSheafific
import Theorems.hex_5e.hex_6c.Thm_LateralTheory_EtaleFoundations_TensUnivDeg_etale_tensor_pairing_lift_eq_locally_res_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivDeg
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.TensUnivDeg
theorem _root_.solution {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) (w : ℤ) :
    Presheaf.IsLocallyInjective Scheme.etaleTopology (alpha τ w) where
  equalizerSieve_mem {U} x y h := by
    obtain ⟨S, hS, hh⟩ := etale_tensor_pairing_lift_eq_locally_res_eq τ hτ w x y h
    exact Scheme.etaleTopology.superset_covering (fun V g hg => hh V g hg) hS
end LateralTheory.EtaleFoundations.TensUnivDeg
