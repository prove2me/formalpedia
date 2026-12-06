-- Prove2me | solution 1 for UpperTheory.Gal.Seam.Spec.htSpecGood_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:56:20.792552+00:00
-- url     : https://prove2.me/submissions/a0b526d2-e799-481a-a001-81965af8e7b4

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
import Theorems.hex_c5.hex_9e.Thm_UpperTheory_Gal_Seam_Spec_mul_inv_nat
import Theorems.hex_77.hex_8f.Thm_UpperTheory_Gal_Seam_Spec_phi_spec
import Theorems.hex_19.hex_ce.Thm_UpperTheory_Gal_Seam_Spec_isHT
import Theorems.hex_90.hex_be.Thm_UpperTheory_Gal_Seam_Spec_nat_entry
import Theorems.hex_ac.hex_dc.Thm_UpperTheory_Gal_Seam_Spec_frame_ex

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
namespace UpperTheory.Gal.Seam.Spec
theorem _root_.solution (hB : CrystallineSemistableComparison.Onto.HTBij) (hI : HdgIso) (hF : CrystallineSemistableComparison.Onto.EtFin) : HTSpecGood := by
  intro l _ K n
  have : FiniteDimensional ℚ_[l] K.1 := K.2
  obtain ⟨P, hP⟩ := hB l K.1
  obtain ⟨e, he⟩ := hI K.1
  have hrank : ∀ M : CrystallineSemistableComparison.Model l K.1, M.Sm → (∃ d, SmoothOfRelativeDimension d M.p) →
      Module.finrank ℚ_[l] (M.V n) = ∑ a ∈ Finset.range (n + 1), Module.finrank K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n) :=
    fun M hM hd => ((hP M hM).2.2 hd.choose hd.choose_spec n).2
  refine ⟨fun M hM hd => frame_ex P e hM (hF l K.1 M hM n) (hrank M hM hd), fun M hM hd F => Phi P e hM F,
    fun M hM hd F => isHT P e hM (hrank M hM hd) ((hP M hM).1 n) F, ?_⟩
  intro M M' hM hM' hd hd' F F' u hu
  have h1 := (phi_spec P e hM' (hrank M' hM' hd') ((hP M' hM').1 n) F').1
  have h2 := (phi_spec P e hM (hrank M hM hd) ((hP M hM).1 n) F).2
  exact mul_inv_nat _ _ _ _ _ _ h1 h2 (nat_entry P e he hM hM' F F' u hu)
end UpperTheory.Gal.Seam.Spec
