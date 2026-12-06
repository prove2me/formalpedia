-- Prove2me | solution 1 for UpperTheory.Gal.Seam.Spec.frame_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:38.282242+00:00
-- url     : https://prove2.me/submissions/ac1b1ab3-5f3b-44a6-be6b-a1e57cca813f

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
import Theorems.hex_e5.hex_33.Thm_UpperTheory_Gal_Seam_Spec_sum_e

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
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
namespace UpperTheory.Gal.Seam.Spec
theorem _root_.solution (P : CrystallineSemistableComparison.HT.HTPre l K.1) (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ}
    (hfd : FiniteDimensional ℚ_[l] (M.V n))
    (hr : Module.finrank ℚ_[l] (M.V n) = ∑ a ∈ Finset.range (n + 1), Module.finrank K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n)) :
    ∃ F : Frame (K := K) M.q n, ∑ a, F.e a = F.d := by
  have := (sm_q hM).1
  have := (sm_q hM).2
  have : ∀ a : Fin (n + 1), FiniteDimensional K.1 (HodgeV (K := K) M.q n a) := fun a => by
    have := (P.fin M hM a n).1
    exact LinearEquiv.finiteDimensional (eqv e M.q a (n - a) n (add_sub_fin a))
  have : FiniteDimensional ℚ_[l] (EtV (K := K) M.q n) := hfd
  exact ⟨⟨_, Module.finBasis ℚ_[l] (EtV (K := K) M.q n), fun a => _,
    fun a => Module.finBasis K.1 (HodgeV (K := K) M.q n a)⟩, sum_e e hM hr _⟩
end UpperTheory.Gal.Seam.Spec
