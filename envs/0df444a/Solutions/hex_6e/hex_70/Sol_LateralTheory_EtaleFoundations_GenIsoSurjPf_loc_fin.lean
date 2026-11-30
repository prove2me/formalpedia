-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.GenIsoSurjPf.loc_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:34:59.166021+00:00
-- url     : https://prove2.me/submissions/a13cb1e2-d3b8-4af4-8cd1-5730244af225

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Theorems.hex_81.hex_28.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d
import Theorems.hex_2b.hex_14.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_top__60ee633b976f
import Theorems.hex_c6.hex_46.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_and__cd8dcc05c0c7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.GenIsoSurjPf
theorem _root_.solution {U : Scheme.{0}} : ∀ (n : ℕ) (P : Fin n → ∀ V : Scheme.{0}, (V ⟶ U) → Prop),
    (∀ m, Loc U (P m)) → Loc U fun V g => ∀ m, P m V g
  | 0, _, _ => loc_top' fun _ _ m => m.elim0
  | n + 1, P, h => loc_mono' (loc_and' (h 0) (solution n (fun m => P m.succ) fun m => h m.succ))
      fun _ _ hv m => Fin.cases hv.1 hv.2 m
end LateralTheory.EtaleFoundations.GenIsoSurjPf
