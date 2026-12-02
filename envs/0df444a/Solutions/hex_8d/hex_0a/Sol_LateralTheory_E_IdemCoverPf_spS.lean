-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.spS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:25.740542+00:00
-- url     : https://prove2.me/submissions/a234fa68-ceb9-4db2-a486-9f3a3b8b63fd

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution (q : Ideal C) (hq : q.IsPrime) : ∃ Q : Ideal (D C), Q.IsPrime ∧ Q.comap (algebraMap C (D C)) = q := by
  let φ : D C →+* C ⧸ q := (Pi.evalRingHom (fun p : PrimeSpectrum C => C ⧸ p.asIdeal) ⟨q, hq⟩).comp
    (D C).val.toRingHom
  haveI := hq
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime φ, ?_⟩
  rw [RingHom.comap_ker]
  have : φ.comp (algebraMap C (D C)) = Ideal.Quotient.mk q := by ext c; rfl
  rw [this, Ideal.mk_ker]
end LateralTheory.E.IdemCoverPf
