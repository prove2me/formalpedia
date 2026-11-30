-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwFil.acr_fil_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:46.642467+00:00
-- url     : https://prove2.me/submissions/45705def-ad75-43aa-bd15-ccc42f9e71e1

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Theorems.hex_9b.hex_0e.Thm_GlobalTheory_CompanionTheory_TwFil_acrisZero_map_dividedXi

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
theorem _root_.solution {A B : PAlg l} {f : A.A →+* B.A} (h : PdOk f) {c : B.W}
    (hc : WittVector.map f A.xi = c * B.xi) (n r : ℕ) : ∀ x ∈ A.Fil n r, h.acr n x ∈ B.Fil n r := by
  have h' : A.Fil n r ≤ (B.Fil n r).comap (h.acr n) := by
    rw [Fil, Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change h.acr n (A.mkAcr n (A.dxi0 k)) ∈ _
    rw [PdOk.acr_mk, acrisZero_map_dividedXi h hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, hk, rfl⟩)
  exact fun x hx => h' hx
end GlobalTheory.CompanionTheory.TwFil
