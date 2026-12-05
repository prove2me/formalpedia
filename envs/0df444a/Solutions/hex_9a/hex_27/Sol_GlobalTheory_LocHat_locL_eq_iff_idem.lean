-- Prove2me | solution 1 for GlobalTheory.LocHat.locL_eq_iff_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:50:17.089232+00:00
-- url     : https://prove2.me/submissions/13522197-ec3d-41a0-9587-3224d009b372

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLatticeEqIffIdempotentComponentsOver
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_LocHat_mem_hat_iff_of_supp
import Theorems.hex_ce.hex_f5.Thm_GlobalTheory_LocHat_locL_le
import Theorems.hex_34.hex_de.Thm_GlobalTheory_LocHat_prV_idem_smul
import Theorems.hex_66.hex_71.Thm_GlobalTheory_StdFrames_cpt_ext
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_StdFrames_toAd_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocHat
open GlobalTheory.StdFrames (cpt cpt_ext toAd_spec)
variable {D : D7} {n : ℕ}
namespace GlobalTheory.LocHat
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (Λ Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)), Λ.FG → Λ'.FG → ∀ v : HeightOneSpectrum (𝓞 D.host.F), Formalism.L2.Herm.locL v Λ = Formalism.L2.Herm.locL v Λ' ↔ ∀ Q : Pl D.host.E, Q.under (𝓞 D.host.F) = v → ∀ y : Fin n → EAf D, idem Q • y ∈ hat Λ ↔ idem Q • y ∈ hat Λ' := by
  intro D n Λ Λ' h h' v
  constructor
  · intro heq Q hQ y
    rw [mem_hat_iff_of_supp h v (prV_idem_smul hQ y), mem_hat_iff_of_supp h' v (prV_idem_smul hQ y), heq]
  · intro H
    exact le_antisymm (locL_le h h' v fun Q hQ y => (H Q hQ y).mp)
      (locL_le h' h v fun Q hQ y => (H Q hQ y).mpr)
end GlobalTheory.LocHat
