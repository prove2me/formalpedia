-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FKum.sg_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:05:10.621395+00:00
-- url     : https://prove2.me/submissions/613e4a0e-e261-416b-902d-1ead93948b46

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.FKum
theorem _root_.solution (G : C ⥤ El M.P) {c c' c'' : C} (φ : c ⟶ c') (ψ : c' ⟶ c'') :
    sg G (φ ≫ ψ) = sg G ψ ≫ sg G φ := by
  have e : mp G (φ ≫ ψ) = mp G φ ≫ mp G ψ := congrArg (fun t => t.1.hom) (G.map_comp φ ψ)
  rw [sg, e]
  exact (congrArg Spec.map ((UgR l).map_comp _ _)).trans (Spec.map_comp _ _)
end GlobalTheory.CompanionTheory.FKum
