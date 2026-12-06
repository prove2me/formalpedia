-- Prove2me | solution 1 for GlobalTheory.LevelActAnyField.cong_of_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:47:38.852693+00:00
-- url     : https://prove2.me/submissions/0a883b62-cbe2-4635-bae6-7466196d1d3a

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_36.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelMoveModuliUniqueUniversalTriple
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_68.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrMoveTransfer
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibility
import Theorems.hex_71.hex_98.Thm_GlobalTheory_LevelActAnyField_cong_of_red
import Theorems.hex_59.hex_6a.Thm_GlobalTheory_LevelActAnyField_transfer_gen
import Theorems.hex_00.hex_46.Thm_GlobalTheory_LevelActAnyField_mem_latHat_frame
import Theorems.hex_53.hex_71.Thm_GlobalTheory_LevSplit_swp_bij
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelActAnyField
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.Pj GlobalTheory.Member GlobalTheory.LevSplit
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LevelActAnyField
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (h : IsSDFrame V β Λ 1) (Pg : Finset (Pl D.host.E))
    {J : Ideal (𝓞 D.host.E)} {M : ℕ} (hIJ : (∏ PP ∈ Pg, PP.asIdeal) * J = Ideal.span {(M : 𝓞 D.host.E)})
    {k : GA D V} (hk : finE V k ∈ St β) (hx : ∀ PP ∈ Pg, redFn β PP (finE V k) = 1) :
    ∀ a ∈ J • latG V 1, ∃ w ∈ latGHat V 1, (finHom V k).1 *ᵥ finVec V a - finVec V a = M • w := by
  refine ((AALev.congruences_agree D V k).2 M J).1 fun b hb z hz => ?_
  rw [mem_latHat_frame h] at hz
  obtain ⟨y, hy, e⟩ := cong_of_red β Λ h.choose_spec.1 Pg hIJ _ hk hx hb hz
  choose y' hy' using fun i => (swp_bij (F := D.host.F) (E := D.host.E)).2 (y i)
  have hy2 : y' ∈ latHat V := (mem_latHat_frame h _).2 (by rw [funext hy']; exact hy)
  exact ⟨y', hy2, transfer_gen (swp D.host.F D.host.E) swp_bij.1 (finHom V k).1
    ((1 : Af D.host.F) ⊗ₜ (b : D.host.E)) z y' y hy' M e⟩
end GlobalTheory.LevelActAnyField
