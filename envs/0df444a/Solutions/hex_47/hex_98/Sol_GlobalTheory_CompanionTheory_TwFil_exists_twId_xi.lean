-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.exists_twId_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:05.152197+00:00
-- url     : https://prove2.me/submissions/0a79677a-657a-4450-966a-487adbed932e

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_bf.hex_73.Thm_GlobalTheory_CompanionTheory_TwFil_exists_gal_xi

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
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.TwFil
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) :
    ∃ c : A.W, WittVector.map (twId σ A) (tw σ A).xi = c * A.xi := by
  obtain ⟨c, hc⟩ := exists_gal_xi σ
  refine ⟨A.sW c, ?_⟩
  have e : WittVector.map (twId σ A) (tw σ A).xi = A.sW (WittVector.map (galOb σ) (xi0 l)) := by
    rw [xi, sW, sW, ← wmap_comp, galois_twist_identity_section, wmap_comp]
  have hc' : WittVector.map (galOb σ) (xi0 l) = c * xi0 l := hc
  rw [e, hc', map_mul]; rfl
end GlobalTheory.CompanionTheory.TwFil
