-- Prove2me | solution 1 for GlobalTheory.KumDlog.AlmostGal.rep_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:23:21.650147+00:00
-- url     : https://prove2.me/submissions/dc7306a6-36f1-41de-ba20-42455196f3df

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_61.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSubOneMemSpanGaloisDifferencesStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_f8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostGaloisCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.KumDlog GlobalTheory.KumDlog.AlmostGal
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {C : Subalgebra (O0 p) Ω} {H : Subgroup (Gal p Ω)}
namespace GlobalTheory.KumDlog.AlmostGal
theorem _root_.solution {F G : Gal p Ω → Ω} (hF : Rep C H F) (e : ∀ h ∈ H, G h = F h) : Rep C H G := by
  obtain ⟨ι, hι, u, v, hu, hv, hF⟩ := hF
  exact ⟨ι, hι, u, v, hu, hv, fun h hh => (e h hh).trans (hF h hh)⟩
end GlobalTheory.KumDlog.AlmostGal
