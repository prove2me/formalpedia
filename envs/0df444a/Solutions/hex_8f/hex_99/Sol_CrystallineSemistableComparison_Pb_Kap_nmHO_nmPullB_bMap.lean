-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.nmHO_nmPullB_bMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:54:05.561322+00:00
-- url     : https://prove2.me/submissions/020d0df7-822b-4202-bccc-62595604e51c

import Mathlib
import Definitions.hex_c2.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomPullGoodRHof
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (s : ℕ)
  (hQN : ∀ T, QB L N s T → QA L N s (((nmB N hL).mor 0).obj T))
  (hQM : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (j : ℕ) (z : HO (QA L N s) j) :
    nmHO (nmPullB L u hu) 1 s j (bMap N s hL hQN j z) = bMap M s hL hQM j (nmHO (nmPullA L u hu) l s j z) := by
  have i1 : RingHomCompTriple L.ι (RingHom.id L.B) L.ι := ⟨RingHom.ext fun _ => rfl⟩
  have i2 : RingHomCompTriple (RingHom.id L.A) L.ι L.ι := ⟨RingHom.ext fun _ => rfl⟩
  have e₁ := CrystallineSemistableComparison.pull_pull L.ι (smB N s hL hQN).o (nmS (nmPullB L u hu) 1 s).o j z
  have e₂ := CrystallineSemistableComparison.pull_pull L.ι (nmS (nmPullA L u hu) l s).o (smB M s hL hQM).o j z
  exact e₁.trans ((CrystallineSemistableComparison.P.prism ((smB N s hL hQN).o.comp (σ'' := L.ι) (nmS (nmPullB L u hu) 1 s).o)
    ((nmS (nmPullA L u hu) l s).o.comp (σ'' := L.ι) (smB M s hL hQM).o)
    (LevelPullbackIdentities.etaPull hL u hu s hQN hQM) (fun T x => rfl) j z).trans e₂.symm)
end CrystallineSemistableComparison.Pb.Kap
