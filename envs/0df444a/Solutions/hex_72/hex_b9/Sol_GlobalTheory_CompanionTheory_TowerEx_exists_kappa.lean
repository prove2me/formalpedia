-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.exists_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:17.969562+00:00
-- url     : https://prove2.me/submissions/7653e5f3-2b1a-4f9f-ab31-0569686d52b2

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_3a.hex_ab.Thm_GlobalTheory_CompanionTheory_TowerEx_exists_factor
import Theorems.hex_f7.hex_49.Thm_GlobalTheory_CompanionTheory_TowerEx_mem_span_iff_of_bijective
import Theorems.hex_8b.hex_ab.Thm_CrystallineSemistableComparison_PAlg_isBase_base
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_13.hex_b2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_coeff
import Theorems.hex_25.hex_db.Thm_CrystallineSemistableComparison_RL_base_acr
import Theorems.hex_b9.hex_81.Thm_CrystallineSemistableComparison_RL_u_mod
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_CompanionTheory_TensOne_isBase_base
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution {O : Type} [CommRing O] (κ : O →+* OC l) :
    ∃ κf : O →+* Ob l ⧸ Ideal.span {pFlat l}, ∀ (o : O) (w : Ainf l),
      Ideal.Quotient.mk (Ideal.span {pFlat l}) (w.coeff 0) = κf o ↔ theta0 l w - κ o ∈ Ideal.span {(l : OC l)} := by
  have hb := (RL.base_acr (base l) (isBase_base)).1.2
  have hm := RL.u_mod (base l)
  obtain ⟨κf, hκ⟩ := exists_factor (base l).aToU1 hm.1 (Ideal.span {pFlat l}) hm.2
    ((Ideal.Quotient.mk (Ideal.span {(l : (base l).U) ^ 1})).comp ((base l).oC.comp κ))
  refine ⟨κf, fun o w => ?_⟩
  refine (hκ o (w.coeff 0)).trans ?_
  have h1 : (base l).aToU1 (w.coeff 0) = Ideal.Quotient.mk _ ((base l).oC (theta0 l w)) := by
    have e1 := (base l).sharpMap_coeff w
    have e2 := (base l).oC_theta0 w
    have e3 : (base l).sW w = w := wmap_id w
    rw [e3] at e2
    rw [e2]
    exact e1
  rw [h1, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, ← map_sub]
  exact mem_span_iff_of_bijective _ hb l _
end GlobalTheory.CompanionTheory.TowerEx
