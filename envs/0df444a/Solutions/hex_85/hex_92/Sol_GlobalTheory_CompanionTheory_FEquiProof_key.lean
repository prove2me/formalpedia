-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FEquiProof.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T20:40:15.756016+00:00
-- url     : https://prove2.me/submissions/1e82b1af-2355-46d6-bea0-f6e97ae13123

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullPullOfPullC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FEquiProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.FEquiProof
theorem _root_.solution (hE : CrystallineSemistableComparison.E.EtNat) (hT : CrystallineSemistableComparison.E.TwUg) (E : EtIn) (H : RIn l) (r : Roots l) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n j : ℕ)
    (x : Ht (l ^ n) (sch.obj (gb M)) j 0) :
    (twMor hT H r M σ n).pull j ((pts H r M (𝟭 _) n).et 0 j x) =
      (pts H r M (𝟭 _) n).et 0 j (pull _ (sch.map (GlobalTheory.Et.galMap (PadicAlgCl l) M.q σ)) _ j x) :=
  hE E.gen (l ^ n) (El M.P) (El M.P) (pM H r M n) (pM H r M n) (gb M) (gb M)
    (pts H r M (𝟭 _) n) (pts H r M (𝟭 _) n) (GlobalTheory.Et.galMap (PadicAlgCl l) M.q σ) (twMor hT H r M σ n)
    (gM H r M σ n) (fun φ => gM_sq hT H r M σ n φ) (fun c f => rfl)
    (fun c => (hT l K σ).2.2 M c.1.obj c.2) 0 (Or.inl rfl) j x
end GlobalTheory.CompanionTheory.FEquiProof
