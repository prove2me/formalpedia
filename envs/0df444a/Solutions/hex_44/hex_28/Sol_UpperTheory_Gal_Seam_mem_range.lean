-- Prove2me | solution 1 for UpperTheory.Gal.Seam.mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:22:54.984787+00:00
-- url     : https://prove2.me/submissions/c080a029-d4ec-4b94-b138-b5c89cd4737a

import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Bridge
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
import Theorems.hex_f4.hex_25.Thm_Formalism_BasicNotions_CmpTie_Compat_incl
import Theorems.hex_f9.hex_d0.Thm_PositivityTheory_LocInh_isCrisDR_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism Formalism.BasicNotions DeRhamPotentiallySemistable.DRPst CrystallineSemistableComparison
open scoped Formalism.Per
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace UpperTheory.Gal.Seam
theorem _root_.solution (T : LocTied6 l P AI) {x : Per6.BdR l} (hx : x ∈ Bcr l) : T.eD.symm x ∈ Set.range P.ιB := by
  have hι : ∀ y, T.eD (P.ιB (T.eB.symm y)) = PositivityTheory.LocInh.ιCD l y :=
    RingHom.congr_fun ((PositivityTheory.LocInh.isCrisDR_iff _).1 T.incl)
  have hinv : ∀ y : Per6.Bcris l, IsUnit y → (PositivityTheory.LocInh.ιCD l y)⁻¹ ∈ (PositivityTheory.LocInh.ιCD l).range := fun y hy =>
    ⟨↑(hy.unit⁻¹), by rw [map_units_inv]; rfl⟩
  have hle : Bcr l ≤ (PositivityTheory.LocInh.ιCD l).range := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨a, rfl⟩ | rfl | rfl)
    · exact ⟨Per6.cB l a, PositivityTheory.LocInh.ιCD_cB a⟩
    · have := hinv _ (PositivityTheory.LocInh.isUnit_cB_l l)
      rwa [PositivityTheory.LocInh.ιCD_cB, map_natCast] at this
    · have := hinv _ (PositivityTheory.LocInh.cB_isFrac l).2.1
      rwa [PositivityTheory.LocInh.ιCD_cB] at this
  obtain ⟨y, rfl⟩ := hle hx
  exact ⟨T.eB.symm y, by rw [← hι, RingEquiv.symm_apply_apply]⟩
end UpperTheory.Gal.Seam
